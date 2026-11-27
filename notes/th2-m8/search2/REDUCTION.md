# From the Lean circuit model to the search model (size never increases)

Lean model (as specified): gates with fan-in <= 2 over AND/OR; AND[] = true, OR[] = false
(fan-in 0 = constant); fan-in 1 = copy; a repeated operand is allowed; reading an
out-of-range wire gives false; the output may be any wire index.

Search model: every gate is AND or OR of two *distinct* earlier wires (inputs or gates),
no constants, the output is the last gate; additionally (normal form, see RULES.md) all gate
vectors on the weight-<=2 points are distinct, nonzero and different from the inputs, and
every non-output wire is read.

Given a Lean circuit C with s gates computing T_2^n (n >= 3):

1. **Out-of-range reads.** Every operand read that the Lean semantics evaluates to false
   (an index outside the wires available to that gate, or outside the circuit) is replaced
   by the constant false. The function computed is unchanged.
   (If the model let a gate read a later in-range gate, evaluation would still have to be
   well founded; then the dependency relation is a DAG and the gates can be renumbered in a
   topological order without changing their number. Out-of-range reads are constants.)
2. **Constant/copy propagation, gate by gate in order.** Each gate becomes exactly one of:
   constant true, constant false, a copy of an earlier non-constant wire, or a genuine
   2-input gate on two distinct non-constant wires:
   AND[] = true, OR[] = false; op[a] = a; op[a,a] = a; AND(false,y) = false, AND(true,y) = y,
   OR(true,y) = true, OR(false,y) = y (operands that are copies are first replaced by their
   source). Constant and copy gates are deleted and their readers redirected. Every gate
   maps to at most one genuine gate, so the size does not increase, and every wire computes
   the same function as before.
3. **Output.** T_2^n is not constant and is not an input (T_2^n(e_i) = 0 != 1 = x_i(e_i)),
   so the output wire resolves to a genuine gate. Gates that are not ancestors of it are
   deleted, and the remaining gates are listed in a topological order ending with it.
4. **Normal form (vector model).** Pass to vectors on the weight-<=2 points. If a gate
   vector is 0, replace the gate by false and repeat step 2; if it equals an input or an
   earlier wire, redirect its readers to that wire and delete it; delete unread gates.
   Each step keeps the output vector equal to the target (it changes no vector on the
   weight-<=2 points), so by th2_extend the circuit still computes T_2^n, and each step
   only removes gates.

The result is a search-model circuit with <= s gates. So "no 18-gate search-model circuit
for T_2^8" (with M(8) >= 18 known, a minimum one would have exactly 18 gates and satisfy
the normal form) implies that no Lean circuit with <= 18 gates computes T_2^8. Conversely,
the 19-gate circuits found here are literally Lean circuits (fan-in 2, earlier operands,
output = last wire).
