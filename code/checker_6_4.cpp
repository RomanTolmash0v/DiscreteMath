// checker.cpp - проверка резолюционного опровержения.
//
// Сборка:  g++ -O2 -std=c++17 checker.cpp -o checker
// Запуск:  ./checker --demo             (встроенные тесты: вывод из п.1 и неверные шаги)
//          ./checker proof_file         (свой файл; имя "-" означает чтение со stdin)
//
// Формат входа (литерал: переменная k - число k, её отрицание - число -k):
//
//   CNF m                      m - число исходных дизъюнктов
//   l1 l2 ... 0                m строк, по дизъюнкту на строку, 0 - конец
//   PROOF p                    p - число шагов вывода
//   i j pivot l1 l2 ... 0      p строк: резольвента дизъюнктов с номерами i и j
//                              по переменной |pivot|, заявленные литералы - l1 l2 ...
//
// Нумерация дизъюнктов сквозная с единицы: сначала m исходных, затем по одному
// дизъюнкту на каждый шаг. Строки, первое слово которых "c", - комментарии.
//
// Вердикт печатается для каждого шага. Код возврата:
//   0 - вывод корректен и заканчивается пустым дизъюнктом,
//   1 - вывод некорректен,
//   2 - неверное использование или ошибка формата входного файла.

#include <algorithm>
#include <cerrno>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <istream>
#include <sstream>
#include <string>
#include <vector>

using Lit = int;
using Clause = std::vector<Lit>;

namespace {

struct Line {
    int no;
    std::vector<std::string> tok;
};

[[noreturn]] void fatal(int line_no, const std::string& msg) {
    std::cerr << "error";
    if (line_no > 0) std::cerr << " (line " << line_no << ")";
    std::cerr << ": " << msg << "\n";
    std::exit(2);
}

void normalize(Clause& c) {
    std::sort(c.begin(), c.end());
    c.erase(std::unique(c.begin(), c.end()), c.end());
}

bool has(const Clause& c, Lit l) {
    return std::binary_search(c.begin(), c.end(), l);
}

bool parse_int(const std::string& s, long long& out) {
    if (s.empty()) return false;
    char* end = nullptr;
    errno = 0;
    long long v = std::strtoll(s.c_str(), &end, 10);
    if (errno != 0 || *end != '\0') return false;
    if (v > 1000000000LL || v < -1000000000LL) return false;
    out = v;
    return true;
}

bool parse_lits(const std::vector<std::string>& tok, size_t from, Clause& out,
                std::string& err) {
    out.clear();
    if (from >= tok.size()) {
        err = "missing terminating 0";
        return false;
    }
    for (size_t k = from; k < tok.size(); ++k) {
        long long v;
        if (!parse_int(tok[k], v)) {
            err = "not an integer: '" + tok[k] + "'";
            return false;
        }
        if (v == 0) {
            if (k + 1 != tok.size()) {
                err = "tokens after terminating 0";
                return false;
            }
            normalize(out);
            return true;
        }
        out.push_back(static_cast<Lit>(v));
    }
    err = "missing terminating 0";
    return false;
}

std::string show(const Clause& c) {
    std::string s = "[";
    for (size_t k = 0; k < c.size(); ++k) {
        if (k) s += ", ";
        s += std::to_string(c[k]);
    }
    return s + "]";
}

std::vector<Line> read_lines(std::istream& in) {
    std::vector<Line> res;
    std::string raw;
    int no = 0;
    while (std::getline(in, raw)) {
        ++no;
        std::istringstream ss(raw);
        Line ln{no, {}};
        std::string w;
        while (ss >> w) ln.tok.push_back(w);
        if (ln.tok.empty() || ln.tok[0] == "c") continue;
        res.push_back(std::move(ln));
    }
    return res;
}

size_t parse_header(const Line& ln, const std::string& keyword) {
    long long v;
    if (ln.tok.size() != 2 || ln.tok[0] != keyword || !parse_int(ln.tok[1], v) ||
        v < 0)
        fatal(ln.no, "expected header '" + keyword + " <count>'");
    return static_cast<size_t>(v);
}
}

int run(std::istream& in) {
    std::vector<Line> lines = read_lines(in);
    size_t pos = 0;
    auto next = [&](const char* what) -> const Line& {
        if (pos >= lines.size())
            fatal(0, std::string("unexpected end of file, expected ") + what);
        return lines[pos++];
    };
    const size_t m = parse_header(next("CNF header"), "CNF");
    std::vector<Clause> clauses;
    for (size_t k = 0; k < m; ++k) {
        const Line& ln = next("clause");
        Clause c;
        std::string err;
        if (!parse_lits(ln.tok, 0, c, err)) fatal(ln.no, "bad clause: " + err);
        clauses.push_back(std::move(c));
    }
    const size_t p = parse_header(next("PROOF header"), "PROOF");
    bool all_ok = true;
    for (size_t step = 1; step <= p; ++step) {
        const Line& ln = next("proof step");
        const auto& tok = ln.tok;
        long long i = 0, j = 0, pivot = 0;
        Clause declared;
        std::string err;
        if (tok.size() < 4 || !parse_int(tok[0], i) || !parse_int(tok[1], j) ||
            !parse_int(tok[2], pivot) || !parse_lits(tok, 3, declared, err)) {
            std::cout << "step " << step << ": INVALID — malformed line"
                      << (err.empty() ? "" : " (" + err + ")")
                      << " (expected: i j pivot lit... 0)\n";
            all_ok = false;
            clauses.emplace_back();
            continue;
        }
        const long long have = static_cast<long long>(clauses.size());
        if (i < 1 || j < 1 || i > have || j > have) {
            std::cout << "step " << step
                      << ": INVALID — parent index out of range (i=" << i
                      << ", j=" << j << ", have " << have << ")\n";
            all_ok = false;
            clauses.push_back(declared);
            continue;
        }
        const Clause& ci = clauses[i - 1];
        const Clause& cj = clauses[j - 1];
        const Lit piv = static_cast<Lit>(pivot);
        const bool ip = has(ci, piv), in = has(ci, -piv);
        const bool jp = has(cj, piv), jn = has(cj, -piv);
        const bool valid_pivot =
            piv != 0 && ((ip && !in && jn && !jp) || (in && !ip && jp && !jn));

        if (!valid_pivot) {
            std::cout << "step " << step << ": INVALID — pivot " << piv
                      << " not on opposite sides (parent " << i << " = "
                      << show(ci) << ", parent " << j << " = " << show(cj)
                      << ")\n";
            all_ok = false;
            clauses.push_back(declared);
            continue;
        }
        Clause expected;
        for (Lit l : ci)
            if (std::abs(l) != std::abs(piv)) expected.push_back(l);
        for (Lit l : cj)
            if (std::abs(l) != std::abs(piv)) expected.push_back(l);
        normalize(expected);
        if (expected != declared) {
            std::cout << "step " << step << ": INVALID — resolvent mismatch\n"
                      << "  expected: " << show(expected) << "\n"
                      << "  declared: " << show(declared) << "\n";
            all_ok = false;
        } else {
            std::cout << "step " << step << ": OK — " << show(declared) << "\n";
        }
        clauses.push_back(declared);
    }
    if (pos != lines.size())
        fatal(lines[pos].no, "unexpected data after the last proof step");
    if (clauses.empty() || !clauses.back().empty()) {
        std::cout << "ERROR: last clause is not empty\n";
        all_ok = false;
    }
    if (all_ok) {
        std::cout << "VERDICT: VALID refutation\n";
        return 0;
    }
    std::cout << "VERDICT: INVALID\n";
    return 1;
}

static const char* const CNF_6_1 =
    "CNF 4\n"
    "1 2 0\n"
    "-1 3 0\n"
    "-2 3 0\n"
    "-3 0\n"
    "PROOF 4\n";

static const char* const DEMO_VALID =
    "2 4 3 -1 0\n"
    "3 4 3 -2 0\n"
    "1 6 2 1 0\n"
    "5 7 1 0\n";

static const char* const DEMO_WRONG_RESOLVENT =
    "2 4 3 -1 0\n"
    "3 4 3 -2 0\n"
    "1 6 2 2 0\n"
    "5 7 1 0\n";

static const char* const DEMO_WRONG_PIVOT =
    "2 4 1 -1 0\n"
    "3 4 3 -2 0\n"
    "1 6 2 1 0\n"
    "5 7 1 0\n";

int demo() {
    struct Case {
        const char* title;
        const char* steps;
    } cases[] = {
        {"Вывод из пункта 1", DEMO_VALID},
        {"Неверная резольвента в шаге 3", DEMO_WRONG_RESOLVENT},
        {"Неверный пивот в шаге 1", DEMO_WRONG_PIVOT},
    };
    for (const Case& c : cases) {
        std::cout << "=== " << c.title << "\n";
        std::istringstream in(std::string(CNF_6_1) + c.steps);
        run(in);
        std::cout << "\n";
    }
    return 0;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--demo") return demo();
    if (argc != 2) {
        std::cerr << "usage: " << argv[0] << " --demo | <proof_file | ->\n";
        return 2;
    }
    if (std::string(argv[1]) == "-") return run(std::cin);
    std::ifstream f(argv[1]);
    if (!f) {
        std::cerr << "error: cannot read file '" << argv[1] << "'\n";
        return 2;
    }
    return run(f);
}