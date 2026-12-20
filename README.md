# Взаимно обратные вычеты в каждом коротком интервале для почти всех простых модулей

Рабочий препринт проекта DTitovAI по задаче Эрдёша №445. Версия рукописи от 2 декабря 2026 года. [Читать PDF](preprint.pdf) · [Исходный текст LaTeX](preprint.tex)

**Основное утверждение (§1, формула (1)).** Для каждого фиксированного $A>0$ и всех достаточно больших $P$ можно исключить $O_A(P/(\log P)^A)$ простых из $[P,2P)$. Для каждого оставшегося простого $p$ положим $H=\lfloor p^{3/4}/(\log p)^{1/50}\rfloor$. В каждом циклическом интервале $I$ из $H$ вычетов лежит не менее $10^{-20}H^2/p$ упорядоченных пар различных элементов $x,y\in I$, для которых $xy\equiv1\pmod p$. Одно исключительное множество годится для всех положений окна, включая окна, проходящие через нуль.

**Scope.** The manuscript claims a logarithmic improvement over the $p^{3/4}$ interval length for a density-one set of primes, uniformly over all translates of the interval for each such prime. Erdős problem 445 remains open. Sections 1–9 give the statement, proof, comparisons with earlier work and verification status. Section 10 is a separate research addendum with stronger claims. [Erdős problem 445](https://www.erdosproblems.com/445) · [Left to Solve](https://lefttosolve.com/p/Erdos445.erdos_445)

### Что проверено в Lean

В каталог `lean/` включены исходники 72 вспомогательных лемм. В них проверены, в частности, тождества для конечных сумм, арифметика показателей в (12) и отдельные шаги перехода от суммарной ошибки к числу исключений. Доказательство самой (1), проверка условий внешних аналитических теорем и асимптотические переходы остаются на бумаге. Авторский статус проверки и сведения об использовании ИИ приведены в §§8–9. Внешняя математическая рецензия и независимое подтверждение новизны пока отсутствуют. [Файлы Lean](lean/)

Для повторной проверки используйте Lean 4.33.1 и Mathlib на коммите `0df444a360eaa60ab8c11dca51a86af692955474`. Следующие команды выполняются из подготовленного каталога этой версии Mathlib. Укажите путь к клону препринта в первой строке. [Версия Mathlib](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)

```sh
preprint_dir=/path/to/erdos-445-logarithmic-windows
for source in "$preprint_dir"/lean/*.lean; do
  lake env lean -DwarningAsError=true "$source" || exit 1
done
```
