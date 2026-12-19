import Extraction
import ShapeBridge
import MetricAudit

/-! Private proof candidate for Kurz, arXiv:2112.12716v2, Conjecture 53.
The upper bound uses neither a twelve-point assumption nor a restriction
on the coordinates. See the independent formulation in MetricAudit. -/
set_option autoImplicit false
namespace Kurz

/-- The upper-bound direction, with no unproved hypotheses. -/
theorem solution : Conjecture53 :=
  upperSeven_of_extraction_and_classification extraction8 classification

/-- The same upper bound displayed with all its quantifiers. -/
theorem at_most_seven (P : Finset (ℝ × ℝ)) (hn : P.card = 13)
    (hc : Compatible (squares P)) : (squares P).card ≤ 7 :=
  solution P hn hc

/-- Exact maximum in terms of perpendicular, equal, positive adjacent
sides and the prohibition on a repeated pair of vertices. -/
theorem metric_solution : IsGreatest MetricCounts 7 := metric_iff.mp solution

#check extraction8
#check classification
#check solution
#check at_most_seven
#check metric_solution
#print axioms extraction8
#print axioms classification
#print axioms solution
#print axioms at_most_seven
#print axioms metric_solution

/-- Expanded statement. Only real coordinates, finite point sets and the
usual inner product and squared lengths occur in the type. In particular
no enumeration, seed, or combinatorial extraction predicate occurs here. -/
theorem exact_statement : IsGreatest
    {n : ℕ | ∃ (P : Finset (ℝ × ℝ)) (F : Finset (Finset (ℝ × ℝ))),
      P.card = 13 ∧
      (∀ S : Finset (ℝ × ℝ), S ∈ F ↔ S ⊆ P ∧
        ∃ (a : ℝ × ℝ) (x y u v : ℝ),
          0 < x^2 + y^2 ∧ x^2 + y^2 = u^2 + v^2 ∧ x*u + y*v = 0 ∧
          S = {a, (a.1+x,a.2+y), (a.1+x+u,a.2+y+v), (a.1+u,a.2+v)}) ∧
      (∀ x y : ℝ × ℝ, x ≠ y → ∀ A ∈ F, ∀ B ∈ F,
        x ∈ A → y ∈ A → x ∈ B → y ∈ B → A = B) ∧
      F.card = n} 7 :=
  metric_solution

#check exact_statement
#print axioms exact_statement

end Kurz
