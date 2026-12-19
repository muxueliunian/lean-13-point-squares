import Normalize
import Mathlib.Tactic.LinearCombination

/-! Exclusion of the ten-contact case. Each oriented completion uses one
of the six ordered coefficient pairs in `opts`. The unknown fifth contact
is an arbitrary complex number z, and each remaining coordinate is affine in z.
A kernel check exhausts all 6^5 coefficient choices without bounding z. -/

namespace Kurz
open Finset

namespace Plain
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
local notation "G" => GaussianInt
local notation "V" => GaussianInt × GaussianInt

/-- Affine forms record the coefficients of z and 1 in four times a coordinate. -/
def meet (u p w : G) : V := (w * p, 10 * (2 - w) * u)
def lhs (u p r w : G) : V := (2 * r - w*p, 20*(2-r) - 10*(2-w)*u)
def delta (x y : V) : G := x.1 * y.2 - x.2 * y.1
def vertices (t a b c : V) : Finset (G × G) :=
  {(0,0), (0,40), (0,20*t.1), (0,20*t.2), (4,0),
    (2*a.1,0), (2*a.2,0), (2*b.1,20*(2-b.1)), (2*b.2,20*(2-b.2)),
    meet t.1 a.1 c.2}
def L (t a b c : V) := lhs t.1 a.1 b.1 c.1
def M (t a b d : V) := lhs t.2 a.2 b.2 d.1
def R (t a c d : V) := meet t.1 a.1 c.2 - meet t.2 a.2 d.2
def pivot (x y : V) := if x.1 = 0 then y else x

/-- L, M and R vanish at any realization.  A nonzero determinant
contradicts this, as does a nonzero constant equation.  Otherwise,
projection against a nonconstant vanishing equation preserves all
distinct vertices, so a collision in the projected set also suffices. -/
def reject (t a b c d : V) : Prop :=
  let x := L t a b c
  let y := M t a b d
  let p := pivot x y
  delta x y ≠ 0 ∨
  (x.1 = 0 ∧ x.2 ≠ 0) ∨
  (y.1 = 0 ∧ y.2 ≠ 0) ∨
  delta p (R t a c d) ≠ 0 ∨
  (p.1 ≠ 0 ∧ ((vertices t a b c).image (delta p)).card ≠ 10)

instance (t a b c d : V) : Decidable (reject t a b c d) := by
  unfold reject
  exact inferInstance

private theorem rejected : ∀ t ∈ opts, ∀ a ∈ opts, ∀ b ∈ opts, ∀ c ∈ opts, ∀ d ∈ opts,
    reject t a b c d := by decide +kernel

#print axioms rejected

noncomputable section
local notation "φ" => GaussianInt.toComplex
def val (z : ℂ) (x : V) := φ x.1 * z + φ x.2

private theorem inconsistent {z : ℂ} {x : V} (h : val z x = 0) (h1 : x.1 = 0) : x.2 = 0 := by
  apply GaussianInt.toComplex_eq_zero.mp
  simp only [val, h1, map_zero, zero_mul, zero_add] at h
  exact h

private theorem delta_eq {z : ℂ} {p : V} (h : val z p = 0) (x : V) :
    φ (delta p x) = φ p.1 * val z x := by
  simp only [val, delta, map_sub, map_mul] at h ⊢
  linear_combination -(φ x.1) * h

private theorem dep {z : ℂ} {x y : V} (hx : val z x = 0) (hy : val z y = 0) :
    delta x y = 0 := by
  apply GaussianInt.toComplex_eq_zero.mp
  change φ (delta x y) = 0
  rw [delta_eq hx, hy, mul_zero]

private theorem card_delta {z : ℂ} {p : V} (hp : val z p = 0) (hn : p.1 ≠ 0)
    (S : Finset (G × G)) :
    (S.image (delta p)).card = (S.image (val z)).card := by
  have inj : Function.Injective φ := fun _ _ h => GaussianInt.toComplex_inj.mp h
  have hne : φ p.1 ≠ 0 := fun h => hn (GaussianInt.toComplex_eq_zero.mp h)
  have inj' : Function.Injective (fun u => φ p.1 * u) := fun _ _ h => mul_left_cancel₀ hne h
  rw [← card_image_of_injective _ inj, ← card_image_of_injective (S.image (val z)) inj',
    image_image, image_image]
  exact congrArg (fun f => (S.image f).card) (funext (fun x => delta_eq hp x))

private theorem impossible {t a b c d : V} {z : ℂ}
    (hr : reject t a b c d) (hL : val z (L t a b c) = 0) (hM : val z (M t a b d) = 0)
    (hR : val z (R t a c d) = 0) :
    ((vertices t a b c).image (val z)).card ≠ 10 := by
  have hp : val z (pivot (L t a b c) (M t a b d)) = 0 := by
    unfold pivot
    split <;> assumption
  rcases hr with he | h1 | h2 | h3 | h4
  · exact (he (dep hL hM)).elim
  · exact (h1.2 (inconsistent hL h1.1)).elim
  · exact (h2.2 (inconsistent hM h2.1)).elim
  · exact (h3 (dep hp hR)).elim
  · rw [← card_delta hp h4.1]
    exact h4.2

/-- Evaluate the affine form determined by two successive square completions. -/
private theorem meet_val {u p w : G} {z x y j : ℂ}
    (h₁ : 2 * (x - 0) = φ u * (10 - 0))
    (h₂ : 2 * (y - 0) = φ p * (z - 0))
    (h₃ : 2 * (j - x) = φ w * (y - x)) :
    val z (meet u p w) = 4 * j := by
  simp only [val, meet, map_mul, map_ofNat, map_sub]
  linear_combination -(2 - φ w) * h₁ - φ w * h₂ - 2 * h₃

private theorem across {r : G} {z x : ℂ}
    (h : 2 * (x - 10) = φ r * (z - 10)) :
    val z (2*r,20*(2-r)) = 4 * x := by
  simp only [val, map_mul, map_ofNat, map_sub]
  linear_combination -2 * h

private theorem lhs_val {u p r w : G} {z x y j : ℂ}
    (h₁ : 2 * (x - 0) = φ u * (10 - 0))
    (h₂ : 2 * (y - 0) = φ p * (z - 0))
    (h₃ : 2 * (j - 10) = φ r * (z - 10))
    (h₄ : 2 * (j - x) = φ w * (y - x)) :
    val z (lhs u p r w) = 0 := by
  have hv : val z (lhs u p r w) = val z (2*r,20*(2-r)) - val z (meet u p w) := by
    simp only [lhs, meet, val, map_sub]
    ring
  rw [hv, across h₃, meet_val h₁ h₂ h₄, sub_self]

private theorem base {u : G} {z x : ℂ}
    (h : 2 * (x - 0) = φ u * (10 - 0)) :
    val z (0,20*u) = 4 * x := by
  simp only [val, map_zero, map_mul, map_ofNat]
  linear_combination -2 * h

private theorem other {p : G} {z x : ℂ}
    (h : 2 * (x - 0) = φ p * (z - 0)) :
    val z (2*p,0) = 4 * x := by
  simp only [val, map_zero, map_mul, map_ofNat]
  linear_combination -2 * h

private theorem val_sub (z : ℂ) (u v : V) :
    val z (u - v) = val z u - val z v := by
  simp only [val, Prod.fst_sub, Prod.snd_sub, map_sub]
  ring

private theorem ten {a b c d z e f g h j : Point} {T A B C D : V}
    (hinj : Function.Injective cx) (ha : cx a = 0) (hb : cx b = 10)
    (hc : 2 * (cx c - 0) = φ T.1 * (10 - 0))
    (hd : 2 * (cx d - 0) = φ T.2 * (10 - 0))
    (he : 2 * (cx e - 0) = φ A.1 * (cx z - 0))
    (hf : 2 * (cx f - 0) = φ A.2 * (cx z - 0))
    (hg : 2 * (cx g - 10) = φ B.1 * (cx z - 10))
    (hh : 2 * (cx h - 10) = φ B.2 * (cx z - 10))
    (hg' : 2 * (cx g - cx c) = φ C.1 * (cx e - cx c))
    (hj : 2 * (cx j - cx c) = φ C.2 * (cx e - cx c))
    (hh' : 2 * (cx h - cx d) = φ D.1 * (cx f - cx d))
    (hj' : 2 * (cx j - cx d) = φ D.2 * (cx f - cx d))
    (hr : reject T A B C D) :
    ({a,b,c,d,z,e,f,g,h,j} : Finset Point).card ≠ 10 := by
  have hL : val (cx z) (L T A B C) = 0 := lhs_val hc he hg hg'
  have hM : val (cx z) (M T A B D) = 0 := lhs_val hd hf hh hh'
  have hR : val (cx z) (R T A C D) = 0 := by
    unfold R
    rw [val_sub, meet_val hc he hj, meet_val hd hf hj', sub_self]
  let k : Point → ℂ := fun p => 4 * cx p
  have hk : Function.Injective k := fun _ _ h => hinj (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h)
  have heq : (vertices T A B C).image (val (cx z)) =
      ({a,b,c,d,z,e,f,g,h,j} : Finset Point).image k := by
    have h0 : val (cx z) (0,0) = 0 := by simp [val]
    have h10 : val (cx z) (0,40) = 4 * 10 := by norm_num [val, map_ofNat]
    have hz : val (cx z) (4,0) = 4 * cx z := by simp [val, map_ofNat]
    simp only [vertices, image_insert, image_singleton, k, ha, hb, mul_zero, h0, h10,
      hz, base (z := cx z) hc, base (z := cx z) hd, other he, other hf, across hg, across hh,
      meet_val hc he hj]
  have hbad := impossible hr hL hM hR
  rwa [heq, card_image_of_injective _ hk] at hbad
end
end Plain

/-- Five pairwise meeting squares cannot have ten distinct contact points
when the first two contacts have been normalized to 0 and 10. -/
theorem no_plain {a b c d z e f g h j : Point} (ha : cx a = 0) (hb : cx b = 10)
    (h₀ : IsSquare {a,b,c,d}) (h₁ : IsSquare {a,z,e,f}) (h₂ : IsSquare {b,z,g,h})
    (h₃ : IsSquare {c,e,g,j}) (h₄ : IsSquare {d,f,h,j}) :
    ({a,b,c,d,z,e,f,g,h,j} : Finset Point).card ≠ 10 := by
  obtain ⟨T,hT,hc,hd⟩ := six h₀
  obtain ⟨A,hA,he,hf⟩ := six h₁
  obtain ⟨B,hB,hg,hh⟩ := six h₂
  obtain ⟨C,hC,hg',hj⟩ := six h₃
  obtain ⟨D,hD,hh',hj'⟩ := six h₄
  simp only [ha, hb] at hc hd he hf hg hh
  exact Plain.ten cx_inj ha hb hc hd he hf hg hh hg' hj hh' hj'
    (Plain.rejected T hT A hA B hB C hC D hD)

#print axioms no_plain

end Kurz
