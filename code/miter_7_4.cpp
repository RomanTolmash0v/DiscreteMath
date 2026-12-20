// miter_7_4.cpp - задача 7, п. 4: митер сдвигов и SAT-решатель.
//
// Основана на mineswinger_5_3.cpp: запись DIMACS, DPLL и разбор модели
// остались прежними, вместо кодировки поля строится КНФ митера по Цейтину.
//
// Сборка:  g++ -O2 -std=c++17 miter_7_4.cpp -o miter
// Запуск:  ./miter                       (n = 4, файлы miter1.cnf и miter2.cnf)
//          ./miter --n 8                 (другая разрядность, 1 <= n <= 30)
//          ./miter --cnf prefix          (файлы prefix1.cnf и prefix2.cnf)
//
// Митер 1: (x << 1) >> 1  против  x                 (ожидается SAT, x = 10...0)
// Митер 2: (x << 1) >> 1  против  x & ((1 << (n-1)) - 1)   (ожидается UNSAT)

#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static int nvars = 0;
static vector<vector<int>> clauses;
static vector<string> names;  // names[v] - имя переменной v
static vector<int> inputs;    // номера переменных x_0, ..., x_{n-1}

// Константы в схеме. 0 в DIMACS - конец строки, поэтому переменной он быть не может.
static const int LFALSE = 0;
static const int LTRUE = INT_MAX;

static int neg(int l) {
    if (l == LFALSE) return LTRUE;
    if (l == LTRUE) return LFALSE;
    return -l;
}

static void addClause(const vector<int>& c) { clauses.push_back(c); }

// Добавляет дизъюнкт, подставив константы: дизъюнкт с истинным литералом выкидывается,
// ложные литералы стираются, повторы склеиваются, дизъюнкт вида (l or not l) выкидывается.
static void addSimplified(const vector<int>& c) {
    vector<int> r;
    for (int l : c) {
        if (l == LTRUE) return;
        if (l == LFALSE) continue;
        if (find(r.begin(), r.end(), -l) != r.end()) return;
        if (find(r.begin(), r.end(), l) == r.end()) r.push_back(l);
    }
    addClause(r);
}

static int newVar(const string& name) {
    names.push_back(name);
    return ++nvars;
}

// z = a xor b, четыре дизъюнкта Цейтина.
static int gateXor(int a, int b, const string& name) {
    int z = newVar(name);
    addSimplified({neg(a), neg(b), neg(z)});
    addSimplified({a, b, neg(z)});
    addSimplified({a, neg(b), z});
    addSimplified({neg(a), b, z});
    return z;
}

// z = a or b, три дизъюнкта Цейтина.
static int gateOr(int a, int b, const string& name) {
    int z = newVar(name);
    addSimplified({neg(a), z});
    addSimplified({neg(b), z});
    addSimplified({a, b, neg(z)});
    return z;
}

// Строит КНФ митера для n-битного x.
// A = (x << 1) >> 1: сдвиг влево теряет старший бит, обратный сдвиг ставит туда 0,
//     поэтому A_i = x_i при i < n-1, а A_{n-1} = 0.
// B = x           при masked == false,
// B = x & маска   при masked == true: маска (1 << (n-1)) - 1 - это 0 в старшем бите и
//     единицы в остальных, поэтому B_i = x_i при i < n-1, а B_{n-1} = 0.
// Митер: M = (A_0 xor B_0) or ... or (A_{n-1} xor B_{n-1}), в КНФ добавляется (M).
static void buildMiter(int n, bool masked, const string& dn, const string& on,
                       const string& rn) {
    nvars = 0;
    clauses.clear();
    names.assign(1, "");
    inputs.clear();
    for (int i = 0; i < n; ++i) inputs.push_back(newVar("x" + to_string(i)));

    vector<int> A(n), B(n);
    for (int i = 0; i < n; ++i) {
        A[i] = (i < n - 1) ? inputs[i] : LFALSE;
        B[i] = masked ? A[i] : inputs[i];
    }

    vector<int> cur;
    vector<pair<int, int>> span;  // какие разряды охватывает вершина дерева OR
    for (int i = 0; i < n; ++i) {
        cur.push_back(gateXor(A[i], B[i], dn + to_string(i)));
        span.push_back({i, i});
    }
    const string sep = (n > 10) ? "_" : "";
    while (cur.size() > 1) {
        vector<int> next;
        vector<pair<int, int>> nspan;
        for (size_t k = 0; k + 1 < cur.size(); k += 2) {
            int lo = span[k].first, hi = span[k + 1].second;
            string name = (cur.size() == 2)
                              ? rn
                              : on + to_string(lo) + sep + to_string(hi);
            next.push_back(gateOr(cur[k], cur[k + 1], name));
            nspan.push_back({lo, hi});
        }
        if (cur.size() % 2 == 1) {
            next.push_back(cur.back());
            nspan.push_back(span.back());
        }
        cur = next;
        span = nspan;
    }
    addClause({cur[0]});
}

static bool writeDIMACS(const string& path, const vector<vector<int>>& cls) {
    ofstream out(path);
    if (!out) return false;
    out << "p cnf " << nvars << " " << cls.size() << "\n";
    for (const auto& c : cls) {
        for (int lit : c) out << lit << ' ';
        out << "0\n";
    }
    return true;
}


static bool propagate(vector<signed char>& a) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (const auto& c : clauses) {
            bool sat = false;
            int un = 0, unlit = 0;
            for (int lit : c) {
                signed char v = a[abs(lit)];
                if (v < 0) {
                    ++un;
                    unlit = lit;
                } else if ((v == 1) == (lit > 0)) {
                    sat = true;
                    break;
                }
            }
            if (sat) continue;
            if (un == 0) return false;
            if (un == 1) {
                a[abs(unlit)] = (unlit > 0) ? 1 : 0;
                changed = true;
            }
        }
    }
    return true;
}

static bool dpll(vector<signed char>& a) {
    if (!propagate(a)) return false;
    int branch = 0;
    for (const auto& c : clauses) {
        bool sat = false;
        int un = 0, unlit = 0;
        for (int lit : c) {
            signed char v = a[abs(lit)];
            if (v < 0) {
                ++un;
                unlit = lit;
            } else if ((v == 1) == (lit > 0)) {
                sat = true;
                break;
            }
        }
        if (sat) continue;
        if (un == 0) return false;
        branch = unlit;
        break;
    }
    if (branch == 0) return true;
    int v = abs(branch);
    for (int val = 1; val >= 0; --val) {
        vector<signed char> b = a;
        b[v] = (signed char)val;
        if (dpll(b)) {
            a = b;
            return true;
        }
    }
    return false;
}

static bool solve(vector<signed char>& model, const vector<vector<int>>& cls) {
    vector<vector<int>> saved = clauses;
    clauses = cls;
    vector<signed char> a(nvars + 1, -1);
    bool ok = dpll(a);
    clauses = saved;
    if (!ok) return false;
    for (int v = 1; v <= nvars; ++v)
        if (a[v] < 0) a[v] = 0;
    model = a;
    return true;
}

// Модель обязана выполнять все дизъюнкты (проверка независимо от решателя).
static bool satisfiesAll(const vector<signed char>& model) {
    for (const auto& c : clauses) {
        bool sat = false;
        for (int lit : c)
            if ((model[abs(lit)] == 1) == (lit > 0)) {
                sat = true;
                break;
            }
        if (!sat) return false;
    }
    return true;
}

static uint32_t inputValue(const vector<signed char>& model) {
    uint32_t x = 0;
    for (size_t i = 0; i < inputs.size(); ++i)
        if (model[inputs[i]] == 1) x |= 1u << i;
    return x;
}

static string bits(uint32_t x, int n) {
    string s;
    for (int i = n - 1; i >= 0; --i) s += (x >> i & 1) ? '1' : '0';
    return s;
}

// Те же значения, но по настоящим операциям над n-битным словом.
static uint32_t shifted(uint32_t x, int n) {
    uint32_t mask = (n == 32) ? 0xFFFFFFFFu : ((1u << n) - 1);
    return ((x << 1) & mask) >> 1;
}

static uint32_t other(uint32_t x, int n, bool masked) {
    return masked ? (x & ((1u << (n - 1)) - 1)) : x;
}

static void runMiter(int n, bool masked, const string& title, const string& file,
                     const string& dn, const string& on, const string& rn) {
    cout << "=== " << title << "\n";
    buildMiter(n, masked, dn, on, rn);
    if (!writeDIMACS(file, clauses)) {
        cerr << "не удалось записать " << file << "\n";
        exit(1);
    }
    cout << "n = " << n << ", переменных " << nvars << ", дизъюнктов " << clauses.size()
         << "\n";
    cout << "DIMACS записан в " << file << "\n";

    vector<signed char> model;
    if (!solve(model, clauses)) {
        cout << "результат: UNSAT — различающего входа нет, схемы равны на всех " << n
             << "-битных x\n";
        return;
    }
    cout << "результат: SAT\n";
    cout << "модель:";
    for (int v = 1; v <= nvars; ++v) cout << ' ' << names[v] << '=' << int(model[v]);
    cout << "\n";
    cout << (satisfiesAll(model) ? "модель удовлетворяет всем дизъюнктам\n"
                                 : "ОШИБКА: модель нарушает дизъюнкт\n");

    uint32_t x = inputValue(model);
    cout << "контрпример: x = " << bits(x, n) << " (" << x << "), (x << 1) >> 1 = "
         << bits(shifted(x, n), n) << ", второй операнд = "
         << bits(other(x, n, masked), n) << "\n";

    if (n > 8) return;
    // Перебор всех контрпримеров: запрещаем найденный вход и решаем заново.
    vector<vector<int>> blocked = clauses;
    vector<uint32_t> found;
    while (true) {
        found.push_back(inputValue(model));
        vector<int> block;
        for (int v : inputs) block.push_back(model[v] == 1 ? -v : v);
        blocked.push_back(block);
        if (!solve(model, blocked)) break;
    }
    sort(found.begin(), found.end());
    int brute = 0;
    for (uint32_t y = 0; y < (1u << n); ++y)
        if (shifted(y, n) != other(y, n, masked)) ++brute;
    cout << "всего контрпримеров: " << found.size() << " (перебор по x даёт " << brute
         << "):";
    for (uint32_t y : found) cout << ' ' << y;
    cout << "\n";
}

int main(int argc, char** argv) {
    int n = 4;
    string prefix = "miter";
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--n" && i + 1 < argc) n = atoi(argv[++i]);
        else if (arg == "--cnf" && i + 1 < argc) prefix = argv[++i];
        else {
            cerr << "неизвестный аргумент: " << arg << "\n";
            return 1;
        }
    }
    if (n < 1 || n > 30) {
        cerr << "n должно быть от 1 до 30\n";
        return 1;
    }

    runMiter(n, false, "митер 1: (x << 1) >> 1 против x", prefix + "1.cnf", "d", "O", "M");
    cout << "по формулам из п. 5: переменных 3n - 1 = " << 3 * n - 1
         << ", дизъюнктов 5n - 2 = " << 5 * n - 2 << "\n\n";
    runMiter(n, true, "митер 2: (x << 1) >> 1 против x & ((1 << (n-1)) - 1)",
             prefix + "2.cnf", "e", "p", "N");
    return 0;
}
