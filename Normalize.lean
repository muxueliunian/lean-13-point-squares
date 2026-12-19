import Kurz13
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace Kurz
open Finset
noncomputable section
local notation "ℤ[i]" => GaussianInt

def cx (p : Point) : ℂ := ⟨p.1, p.2⟩

theorem cx_inj : Function.Injective cx :=
  fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- Twice the two remaining corner displacements, relative to an ordered pair. -/
def opts : Finset (ℤ[i] × ℤ[i]) :=
  {(⟨0,2⟩,⟨2,2⟩), (⟨2,2⟩,⟨0,2⟩),
   (⟨0,-2⟩,⟨2,-2⟩), (⟨2,-2⟩,⟨0,-2⟩),
   (⟨1,1⟩,⟨1,-1⟩), (⟨1,-1⟩,⟨1,1⟩)}

theorem cx_leftA (p q : Point) :
    cx (leftA p q) = cx p + Complex.I * (cx q - cx p) := by
  apply Complex.ext <;> simp [cx, leftA, sub_eq_add_neg]

theorem cx_leftB (p q : Point) :
    cx (leftB p q) = cx q + Complex.I * (cx q - cx p) := by
  apply Complex.ext <;> simp [cx, leftB, sub_eq_add_neg]

/-- An orientation-preserving similarity with target segment [0,10]. -/
theorem normalize {a b : Point} (hn : a ≠ b) :
    ∃ f : Point ↪ Point, PreservesTurns f ∧ cx (f a) = 0 ∧ cx (f b) = 10 := by
  have hz : cx b - cx a ≠ 0 := sub_ne_zero.mpr (cx_inj.ne hn.symm)
  let k : ℂ := 10 / (cx b - cx a)
  have hk : k ≠ 0 := div_ne_zero (by norm_num) hz
  let z (p : Point) := k * (cx p - cx a)
  let f : Point ↪ Point := ⟨fun p => ((z p).re, (z p).im), by
    intro x y h
    have he : z x = z y := Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact cx_inj (sub_left_inj.mp (mul_left_cancel₀ hk he))⟩
  have hf (p : Point) : cx (f p) = k * (cx p - cx a) := rfl
  refine ⟨f, ?_, by simp [hf], ?_⟩
  · intro p q
    constructor <;> apply cx_inj <;> simp only [hf, cx_leftA, cx_leftB] <;> ring
  · rw [hf]
    exact div_mul_cancel₀ _ hz

private theorem rotate_square (a b : Point) :
    corners b (leftB a b) = corners a b := by
  ext p
  simp only [corners, leftA, leftB, mem_insert, mem_singleton]
  ring_nf
  tauto

/-- Choose any specified corner as the start of the oriented side. -/
private theorem rooted_square {S : Finset Point} {a : Point}
    (hs : IsSquare S) (ha : a ∈ S) : ∃ q, S = corners a q := by
  obtain ⟨p, q, _, rfl⟩ := hs
  simp only [corners, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨q, rfl⟩
  · exact ⟨_, (rotate_square _ _).symm⟩
  · exact ⟨leftB q (leftB p q), by rw [rotate_square, rotate_square]⟩
  · have h : leftA p q = leftB q (leftB p q) := by
      apply Prod.ext <;> simp only [leftA, leftB] <;> ring
    rw [h]
    exact ⟨leftB (leftB p q) (leftB q (leftB p q)), by
      rw [rotate_square, rotate_square, rotate_square]⟩

private theorem remove_head {a : Point} {s t : Finset Point} {k : ℕ}
    (h : insert a s = insert a t) (hc : (insert a s).card = k + 1)
    (hs : s.card ≤ k) (ht : t.card ≤ k) : s = t ∧ s.card = k := by
  have has : a ∉ s := by
    intro ha
    rw [insert_eq_self.mpr ha] at hc
    omega
  have hat : a ∉ t := by
    intro ha
    rw [h, insert_eq_self.mpr ha] at hc
    omega
  rw [card_insert_of_notMem has] at hc
  have he := congrArg (fun r : Finset Point => r.erase a) h
  simp only [erase_insert has, erase_insert hat] at he
  exact ⟨he, by omega⟩

private theorem match_pair {c d x y : Point}
    (h : ({c,d} : Finset Point) = {x,y}) (hc : ({c,d} : Finset Point).card = 2) :
    (c = x ∧ d = y) ∨ (c = y ∧ d = x) := by
  have hm : c ∈ ({x,y} : Finset Point) := by rw [← h]; simp
  rcases mem_insert.mp hm with e | e
  · subst x
    exact Or.inl ⟨rfl, singleton_inj.mp (remove_head h hc (by simp) (by simp)).1⟩
  · have ey := mem_singleton.mp e
    subst y
    rw [pair_comm x c] at h
    exact Or.inr ⟨rfl, singleton_inj.mp (remove_head h hc (by simp) (by simp)).1⟩

private theorem match_triple {b c d x y z : Point}
    (h : ({b,c,d} : Finset Point) = {x,y,z})
    (hc : ({b,c,d} : Finset Point).card = 3) :
    (b = x ∧ ((c = y ∧ d = z) ∨ (c = z ∧ d = y))) ∨
    (b = y ∧ ((c = x ∧ d = z) ∨ (c = z ∧ d = x))) ∨
    (b = z ∧ ((c = x ∧ d = y) ∨ (c = y ∧ d = x))) := by
  have hm : b ∈ ({x,y,z} : Finset Point) := by rw [← h]; simp
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with e | e | e
  · subst x
    exact Or.inl ⟨rfl, (remove_head h hc card_le_two card_le_two).elim match_pair⟩
  · subst y
    rw [insert_comm x b] at h
    exact Or.inr (Or.inl ⟨rfl, (remove_head h hc card_le_two card_le_two).elim match_pair⟩)
  · subst z
    rw [pair_comm y b, insert_comm x b] at h
    exact Or.inr (Or.inr ⟨rfl, (remove_head h hc card_le_two card_le_two).elim match_pair⟩)

/-- The second vertex is a neighbour in either direction, or the opposite
vertex. Each choice leaves two orders for the remaining vertices. -/
theorem six {a b c d : Point} (hs : IsSquare {a,b,c,d}) :
    ∃ t ∈ opts, 2 * (cx c - cx a) = (t.1 : ℂ) * (cx b - cx a) ∧
                2 * (cx d - cx a) = (t.2 : ℂ) * (cx b - cx a) := by
  obtain ⟨q,hq⟩ := rooted_square hs (show a ∈ ({a,b,c,d} : Finset Point) by simp)
  unfold corners at hq
  obtain ⟨h,hc⟩ := remove_head hq (square_card hs) card_le_three card_le_three
  rcases match_triple h hc with ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ |
    ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · refine ⟨(⟨2,2⟩,⟨0,2⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring
  · refine ⟨(⟨0,2⟩,⟨2,2⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring
  · refine ⟨(⟨1,-1⟩,⟨1,1⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring
  · refine ⟨(⟨1,1⟩,⟨1,-1⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring
  · refine ⟨(⟨0,-2⟩,⟨2,-2⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring
  · refine ⟨(⟨2,-2⟩,⟨0,-2⟩), by decide +kernel, ?_, ?_⟩
    all_goals apply Complex.ext <;> norm_num [cx, leftA, leftB] <;> ring

#print axioms cx_inj
#print axioms normalize
#print axioms six

end
end Kurz
