import Squares

/-! Exact checks for the four normalized 11-point sets.
This file does not claim these cases exhaust all configurations. -/

namespace Kurz
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

/-- Find a missing corner from an oriented side and a third known vertex. -/
def candidates {R : Type} [Add R] [Sub R] [DecidableEq R] (P : Finset (Pt R)) : Finset (Pt R) :=
  ((P ×ˢ P).filter fun e =>
    e.1 ≠ e.2 ∧ leftA e.1 e.2 ∈ P ∧ leftB e.1 e.2 ∉ P).image
    fun e => leftB e.1 e.2

/-- Two successive additions of corners, skipping inadmissible children. -/
def SmallTree (P : Finset (Pt ℤ)) : Prop :=
  (squares P).card ≤ 6 ∧
  ∀ p ∈ candidates P, Compatible (squares (insert p P)) →
    (squares (insert p P)).card ≤ 7 ∧
    ∀ q ∈ candidates (insert p P), Compatible (squares (insert q (insert p P))) →
      (squares (insert q (insert p P))).card ≤ 7

instance (P : Finset (Pt ℤ)) : Decidable (SmallTree P) := by
  unfold SmallTree
  infer_instance

def seedA : Finset (Pt ℤ) :=
  {(-1,-7),(0,0),(2,4),(3,-9),(4,-2),(6,-8),(6,2),(7,-1),(9,3),(10,0),(12,-6)}
def seedB : Finset (Pt ℤ) :=
  {(-1,7),(0,0),(2,-4),(3,9),(4,2),(6,-2),(6,8),(7,1),(9,-3),(10,0),(12,6)}
def seedC : Finset (Pt ℤ) :=
  {(0,0),(5,-25),(10,-20),(10,0),(15,-15),(15,15),(20,10),(25,5),(30,-20),(30,-10),(30,0)}
def seedD : Finset (Pt ℤ) :=
  {(0,0),(5,25),(10,0),(10,20),(15,-15),(15,15),(20,-10),(25,-5),(30,0),(30,10),(30,20)}
theorem certA : seedA.card = 11 ∧ SmallTree seedA := by decide +kernel
#print axioms certA
theorem certB : seedB.card = 11 ∧ SmallTree seedB := by decide +kernel
#print axioms certB
theorem certC : seedC.card = 11 ∧ SmallTree seedC := by decide +kernel
#print axioms certC
theorem certD : seedD.card = 11 ∧ SmallTree seedD := by decide +kernel
#print axioms certD

noncomputable section

private theorem turn_corners (a b : Point) :
    corners b (leftB a b) = corners a b := by
  ext p
  simp only [corners, leftA, leftB, mem_insert, mem_singleton]
  ring_nf
  tauto

private theorem as_last {A : Finset Point} {p : Point} (ha : IsSquare A) (hp : p ∈ A) :
    ∃ a b, A = corners a b ∧ p = leftB a b := by
  obtain ⟨a,b,_,rfl⟩ := ha
  simp only [corners, mem_insert, mem_singleton] at hp
  rcases hp with he | he | he | he <;> subst p
  · refine ⟨leftB a b, leftB b (leftB a b), by rw [turn_corners, turn_corners], ?_⟩
    simp only [leftB]; ring_nf
  · refine ⟨leftB b (leftB a b), leftB (leftB a b) (leftB b (leftB a b)),
      by rw [turn_corners, turn_corners, turn_corners], ?_⟩
    simp only [leftB]; ring_nf
  · exact ⟨a,b,rfl,rfl⟩
  · refine ⟨b, leftB a b, (turn_corners a b).symm, ?_⟩
    simp only [leftA, leftB]; ring_nf

private theorem candidate_real {P : Finset Point} {p : Point}
    (hp : p ∉ P) (h : ∃ A ∈ squares (insert p P), p ∈ A) :
    p ∈ candidates P := by
  obtain ⟨A,hA,hpa⟩ := h
  obtain ⟨hs,ht⟩ := mem_squares.mp hA
  obtain ⟨a,b,rfl,rfl⟩ := as_last ht hpa
  have hn : a ≠ b := by
    intro he
    subst b
    have hh := square_card ht
    simp [corners, leftA, leftB] at hh
  have hd : a ≠ leftB a b ∧ b ≠ leftB a b ∧ leftA a b ≠ leftB a b := by
    refine ⟨?_,?_,?_⟩
    all_goals
      intro he
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      simp only [leftA, leftB] at hx hy
      exact hn (Prod.ext (by linarith) (by linarith))
  simp only [corners, insert_subset_iff, singleton_subset_iff, mem_insert] at hs
  exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr
    ⟨hs.1.resolve_left hd.1, hs.2.1.resolve_left hd.2.1⟩, hn,
    hs.2.2.2.resolve_left hd.2.2, hp⟩, rfl⟩

/-- A fresh *real* point that makes a square with an integer set is among
    the explicitly generated, integral candidates. -/
theorem new_corner_integral {P : Finset (Pt ℤ)} {p : Point}
    (hp : p ∉ P.map liftPoint) (h : ∃ A ∈ squares (insert p (P.map liftPoint)), p ∈ A) :
    ∃ z ∈ candidates P, liftPoint z = p := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp (candidate_real hp h)
  obtain ⟨hm,hn,hc,hd⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  change a ∈ P.map liftPoint at ha
  change b ∈ P.map liftPoint at hb
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
  have he : liftPoint (leftB x y) = leftB (liftPoint x) (liftPoint y) := by
    simp [liftPoint, leftB]
  have he' : liftPoint (leftA x y) = leftA (liftPoint x) (liftPoint y) := by
    simp [liftPoint, leftA]
  refine ⟨leftB x y, mem_image.mpr ⟨(x,y), mem_filter.mpr
    ⟨mem_product.mpr ⟨hx,hy⟩, fun e => hn (congrArg liftPoint e), ?_, ?_⟩, rfl⟩, he⟩
  · exact (mem_map' liftPoint).mp (he'.symm ▸ hc : liftPoint (leftA x y) ∈ P.map liftPoint)
  · intro hbad
    exact hd (mem_map.mpr ⟨_, hbad, he⟩)

#print axioms new_corner_integral
end
end Kurz
