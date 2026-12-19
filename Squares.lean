import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-
  Sascha Kurz, arXiv:2112.12716v2, Conjecture 53.
  All coordinates are exact.  No orientation is excluded.
-/
namespace Kurz
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev Pt (R : Type) := R × R

section
variable {R : Type} [Add R] [Sub R] [DecidableEq R]

/-- Starting at a, rotate the directed side b-a counterclockwise by 90 degrees. -/
def leftA (a b : Pt R) : Pt R := (a.1 - (b.2 - a.2), a.2 + (b.1 - a.1))
def leftB (a b : Pt R) : Pt R := (b.1 - (b.2 - a.2), b.2 + (b.1 - a.1))

def corners (a b : Pt R) : Finset (Pt R) := {a, b, leftB a b, leftA a b}

/-- Geometric specification, independent of the enumeration procedure. -/
def IsSquare (S : Finset (Pt R)) : Prop := ∃ a b : Pt R, a ≠ b ∧ S = corners a b

/-- Enumerate directed sides, then forget orientation and the starting corner.
    Finset.image removes duplicate sets of vertices. -/
def squares (P : Finset (Pt R)) : Finset (Finset (Pt R)) :=
  ((P ×ˢ P).filter fun e =>
    e.1 ≠ e.2 ∧ leftA e.1 e.2 ∈ P ∧ leftB e.1 e.2 ∈ P).image
    fun e => corners e.1 e.2

variable {X : Type} [DecidableEq X]
def Compatible (F : Finset (Finset X)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1

instance (F : Finset (Finset X)) : Decidable (Compatible F) := by
  unfold Compatible
  infer_instance

theorem mem_squares {P S : Finset (Pt R)} :
    S ∈ squares P ↔ S ⊆ P ∧ IsSquare S := by
  unfold squares
  constructor
  · intro h
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := mem_image.mp h
    simp only [mem_filter, mem_product] at hab
    obtain ⟨⟨ha, hb⟩, hn, hc, hd⟩ := hab
    exact ⟨by simp [corners, insert_subset_iff, singleton_subset_iff, ha, hb, hc, hd], a, b, hn, rfl⟩
  · rintro ⟨h, a, b, hn, rfl⟩
    simp only [corners, insert_subset_iff, singleton_subset_iff] at h
    exact mem_image.mpr ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨h.1, h.2.1⟩,
      hn, h.2.2.2, h.2.2.1⟩, rfl⟩
end

/-- Appendix D, rightmost diagram.  x goes right, y goes up, origin at bottom left. -/
def sample : Finset (Pt ℤ) :=
  {(1,6), (2,6), (3,6), (4,6), (5,5), (2,4), (6,4),
   (1,3), (4,3), (0,2), (4,2), (4,1), (4,0)}

#eval (sample.card, (squares sample).card, decide (Compatible (squares sample)))
theorem sample_size : sample.card = 13 := by decide +kernel
theorem sample_count : (squares sample).card = 7 := by decide +kernel
theorem sample_valid : Compatible (squares sample) := by decide +kernel
#print axioms sample_count
#print axioms sample_valid

noncomputable section

abbrev Point := Pt ℝ

def liftPoint : Pt ℤ ↪ Point :=
  ⟨fun p => (p.1, p.2), by
    intro a b h
    apply Prod.ext
    · exact Int.cast_injective (α := ℝ) (congrArg Prod.fst h)
    · exact Int.cast_injective (α := ℝ) (congrArg Prod.snd h)⟩

def liftBlock : Finset (Pt ℤ) ↪ Finset Point :=
  ⟨Finset.map liftPoint, Finset.map_injective liftPoint⟩

theorem corners_lift (a b : Pt ℤ) :
    liftBlock (corners a b) = corners (liftPoint a) (liftPoint b) := by
  change (corners a b).map liftPoint = _
  simp [corners, map_insert, leftA, leftB, liftPoint]

/-- Exact bridge between integer computation and *all* real squares of the lifted sample. -/
theorem squares_lift (P : Finset (Pt ℤ)) :
    squares (P.map liftPoint) = (squares P).map liftBlock := by
  ext S
  rw [mem_map, mem_squares]
  constructor
  · rintro ⟨h,a,b,hab,rfl⟩
    have ha := h (show a ∈ corners a b by simp [corners])
    have hb := h (show b ∈ corners a b by simp [corners])
    obtain ⟨x,_,rfl⟩ := mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := mem_map.mp hb
    refine ⟨corners x y, mem_squares.mpr ⟨?_, x, y, fun e => hab (congrArg liftPoint e), rfl⟩,
      corners_lift x y⟩
    rw [← corners_lift] at h
    exact map_subset_map.mp h
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨h,a,b,hab,rfl⟩ := mem_squares.mp hT
    exact ⟨map_subset_map.mpr h, liftPoint a, liftPoint b,
      fun e => hab (liftPoint.injective e), corners_lift a b⟩

theorem compatible_lift {F : Finset (Finset (Pt ℤ))} (h : Compatible F) :
    Compatible (F.map liftBlock) := by
  intro A ha B hb hne
  obtain ⟨C,hc,rfl⟩ := mem_map.mp ha
  obtain ⟨D,hd,rfl⟩ := mem_map.mp hb
  change (C.map liftPoint ∩ D.map liftPoint).card ≤ 1
  rw [← map_inter, card_map]
  exact h C hc D hd (fun e => hne (congrArg liftBlock e))

def examplePoints := sample.map liftPoint

theorem verified_example :
    examplePoints.card = 13 ∧ (squares examplePoints).card = 7 ∧
    Compatible (squares examplePoints) := by
  unfold examplePoints
  rw [squares_lift, card_map, card_map]
  exact ⟨sample_size, sample_count, compatible_lift sample_valid⟩

#print axioms squares_lift
#print axioms verified_example

/-- A metric description: a parallelogram with perpendicular sides of equal
    positive length.  Both choices of handedness are allowed. -/
def MetricSquare (S : Finset Point) : Prop :=
  ∃ (a : Point) (x y u v : ℝ),
    0 < x^2 + y^2 ∧ x^2 + y^2 = u^2 + v^2 ∧ x*u + y*v = 0 ∧
    S = {a, (a.1+x, a.2+y), (a.1+x+u, a.2+y+v), (a.1+u, a.2+v)}

private theorem right_angle {x y u v : ℝ}
    (hlen : x^2 + y^2 = u^2 + v^2) (hdot : x*u + y*v = 0) :
    (u = -y ∧ v = x) ∨ (u = y ∧ v = -x) := by
  have hd : (x*v - y*u)^2 = (x^2 + y^2)^2 := by
    calc
      _ = (x^2+y^2)*(u^2+v^2) - (x*u+y*v)^2 := by ring
      _ = _ := by rw [← hlen, hdot]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd with hp|hn
  · left
    have h : (u+y)^2 + (v-x)^2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (v-x)], by nlinarith [sq_nonneg (u+y)]⟩
  · right
    have h : (u-y)^2 + (v+x)^2 = 0 := by linarith
    exact ⟨by nlinarith [sq_nonneg (v+x)], by nlinarith [sq_nonneg (u-y)]⟩

theorem isSquare_iff_metric {S : Finset Point} : IsSquare S ↔ MetricSquare S := by
  constructor
  · rintro ⟨a,b,hn,rfl⟩
    refine ⟨a, b.1-a.1, b.2-a.2, -(b.2-a.2), b.1-a.1, ?_, by ring, by ring, ?_⟩
    · by_contra! h
      apply hn
      exact Prod.ext (by nlinarith [sq_nonneg (b.2-a.2)]) (by nlinarith [sq_nonneg (b.1-a.1)])
    · simp [corners, leftA, leftB, sub_eq_add_neg, add_left_comm]
  · rintro ⟨a,x,y,u,v,hp,hlen,hdot,rfl⟩
    rcases right_angle hlen hdot with ⟨hu, hv⟩ | ⟨hu, hv⟩
    all_goals subst u v
    · refine ⟨a, (a.1+x, a.2+y), ?_, ?_⟩
      · intro he
        have h₁ : x = 0 := by have h := congrArg Prod.fst he; simp at h; exact h
        have h₂ : y = 0 := by have h := congrArg Prod.snd he; simp at h; exact h
        simp [h₁,h₂] at hp
      · simp only [corners, leftA, leftB]
        ring_nf
    · refine ⟨a, (a.1+y, a.2+ -x), ?_, ?_⟩
      · intro he
        have h₁ : y = 0 := by have h := congrArg Prod.fst he; simp at h; exact h
        have h₂ : x = 0 := by have h := congrArg Prod.snd he; simp at h; exact h
        simp [h₁,h₂] at hp
      · ext p
        simp only [corners, leftA, leftB, mem_insert, mem_singleton]
        ring_nf
        tauto

theorem square_card {S : Finset Point} (h : IsSquare S) : S.card = 4 := by
  obtain ⟨a,b,hne,rfl⟩ := h
  refine card_eq_four.mpr ⟨a,b,leftB a b,leftA a b,hne,?_,?_,?_,?_,?_,rfl⟩
  all_goals
    intro he
    have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    simp only [leftA, leftB] at hx hy
    exact hne (Prod.ext (by linarith) (by linarith))

#print axioms isSquare_iff_metric
#print axioms square_card

/-- This is the metric, extensional specification in the real plane. -/
theorem mem_squares_real {P S : Finset Point} :
    S ∈ squares P ↔ S ⊆ P ∧ MetricSquare S := by
  rw [mem_squares, isSquare_iff_metric]

#print axioms mem_squares_real
end
end Kurz
