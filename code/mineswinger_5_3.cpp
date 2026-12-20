#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;

static int H = 0, W = 0;
static vector<vector<int>> board;
static vector<vector<int>> clauses;
static int nvars = 0;

static int varId(int i, int j) { return i * W + j + 1; }

static void addClause(const vector<int>& c) { clauses.push_back(c); }

static void buildCNF() {
    nvars = H * W;
    clauses.clear();
    for (int i = 0; i < H; ++i) {
        for (int j = 0; j < W; ++j) {
            int k = board[i][j];
            if (k < 0) continue;
            addClause({-varId(i, j)});
            vector<int> nb;
            for (int di = -1; di <= 1; ++di) {
                for (int dj = -1; dj <= 1; ++dj) {
                    if (di == 0 && dj == 0) continue;
                    int ni = i + di, nj = j + dj;
                    if (ni >= 0 && ni < H && nj >= 0 && nj < W)
                        nb.push_back(varId(ni, nj));
                }
            }
            int s = (int)nb.size();
            if (k > s) {
                addClause({});
                continue;
            }
            int atMost = k + 1;
            if (atMost <= s) {
                for (int mask = 0; mask < (1 << s); ++mask) {
                    if (__builtin_popcount((unsigned)mask) != atMost) continue;
                    vector<int> c;
                    for (int b = 0; b < s; ++b)
                        if (mask >> b & 1) c.push_back(-nb[b]);
                    addClause(c);
                }
            }
            int atLeast = s - k + 1;
            if (atLeast >= 1 && atLeast <= s) {
                for (int mask = 0; mask < (1 << s); ++mask) {
                    if (__builtin_popcount((unsigned)mask) != atLeast) continue;
                    vector<int> c;
                    for (int b = 0; b < s; ++b)
                        if (mask >> b & 1) c.push_back(nb[b]);
                    addClause(c);
                }
            }
        }
    }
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

static vector<int> hiddenVars() {
    vector<int> res;
    for (int i = 0; i < H; ++i)
        for (int j = 0; j < W; ++j)
            if (board[i][j] < 0) res.push_back(varId(i, j));
    return res;
}

static bool readBoard(const string& path) {
    ifstream in(path);
    if (!in) return false;
    if (!(in >> H >> W) || H <= 0 || W <= 0) return false;
    board.assign(H, vector<int>(W, -1));
    for (int i = 0; i < H; ++i) {
        for (int j = 0; j < W; ++j) {
            string t;
            if (!(in >> t)) return false;
            if (t == "." || t == "?") board[i][j] = -1;
            else board[i][j] = stoi(t);
        }
    }
    return true;
}

static void setBoard(const vector<string>& rows) {
    H = (int)rows.size();
    W = (int)rows[0].size();
    board.assign(H, vector<int>(W, -1));
    for (int i = 0; i < H; ++i)
        for (int j = 0; j < W; ++j) {
            char c = rows[i][j];
            board[i][j] = (c == '.' || c == '?') ? -1 : (c - '0');
        }
}

int main(int argc, char** argv) {
    bool changed = false;
    string boardFile, cnfFile = "field.cnf";
    for (int i = 1; i < argc; ++i) {
        string arg = argv[i];
        if (arg == "--changed") changed = true;
        else if (arg == "--board" && i + 1 < argc) boardFile = argv[++i];
        else if (arg == "--cnf" && i + 1 < argc) cnfFile = argv[++i];
        else {
            cerr << "неизвестный аргумент: " << arg << "\n";
            return 1;
        }
    }
    if (!boardFile.empty()) {
        if (!readBoard(boardFile)) {
            cerr << "не удалось прочитать поле из " << boardFile << "\n";
            return 1;
        }
    } else if (changed) {
        setBoard({"....", ".311", ".000", ".100"});
    } else {
        setBoard({"....", ".311", ".100", ".100"});
    }
    buildCNF();

    if (!writeDIMACS(cnfFile, clauses)) {
        cerr << "не удалось записать " << cnfFile << "\n";
        return 1;
    }
    cout << "поле " << H << "x" << W << ", переменных " << nvars
         << ", дизъюнктов " << clauses.size() << "\n";
    cout << "DIMACS записан в " << cnfFile << "\n";
    vector<signed char> model;
    if (!solve(model, clauses)) {
        cout << "результат: UNSAT — расстановки, согласованной с числами, нет\n";
        return 0;
    }
    cout << "результат: SAT\n";
    vector<int> hid = hiddenVars();
    cout << "мины:";
    int mines = 0;
    for (int v : hid) {
        if (model[v] == 1) {
            int idx = v - 1;
            cout << " (" << idx / W + 1 << "," << idx % W + 1 << ")";
            ++mines;
        }
    }
    if (mines == 0) cout << " нет";
    cout << "\n";
    vector<vector<int>> blocked = clauses;
    vector<int> block;
    for (int v : hid) block.push_back(model[v] == 1 ? -v : v);
    blocked.push_back(block);
    vector<signed char> second;
    if (solve(second, blocked)) cout << "решение не единственное\n";
    else cout << "второго решения нет, расстановка единственна\n";
    return 0;
}
