import SeedBridge
import Mathlib.Tactic.LinearCombination

/-!
Eleven-point classification. Eliminate five complex square constraints to
two equations in a single arbitrary complex number. The finite checks cover
all 6^5 ordered corner choices, including the singular branches.
-/

namespace Kurz.Triple
open Finset
local notation "G" => GaussianInt
local notation "T" => GaussianInt × GaussianInt
local notation "η" => GaussianInt.toComplex
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSectionVars false

/-- The two equations left after eliminating all but the first contact x.
    Each has the form den * x = num.  No division or rounding is used. -/
def den (u v t r : G) : G := t * u - v * r
def num (u v t : G) : G := 20 * (2 - v) - 10 * t * (2 - u)

def embeds (D : G) (P : Finset G) (B : Finset (Pt ℤ)) : Prop :=
  ∀ p ∈ B, (⟨p.1,p.2⟩ : G) * D ∈ P

instance (D : G) (P : Finset G) (B : Finset (Pt ℤ)) : Decidable (embeds D P B) := by
  unfold embeds
  infer_instance

/-- All eleven points multiplied by the common denominator 8D. -/
def scaled (u v r s t : T) (D N : G) : Finset G :=
  let ax := 20 * (2-u.1) * D + 2 * u.1 * N
  let bx := 20 * (2-u.2) * D + 2 * u.2 * N
  let ay := 20 * (2-v.1) * D + v.1 * r.1 * N
  let by' := 20 * (2-v.2) * D + v.2 * r.1 * N
  {0, 80*D, 8*N, 2*ax, 2*bx, 4*r.1*N, 2*ay, 2*by', 4*r.2*N, s.2*ax, t.2*bx}

def ok (D : G) (P : Finset G) : Prop :=
  P.card ≠ 11 ∨ embeds (8*D) P seedA ∨ embeds (8*D) P seedB ∨
    embeds (8*D) P seedC ∨ embeds (8*D) P seedD ∨ embeds (4*D) P badSeed

instance (D : G) (P : Finset G) : Decidable (ok D P) := by
  unfold ok
  infer_instance

def check (u v r s t : T) : Prop :=
  let a := den u.1 v.1 s.1 r.1
  let b := num u.1 v.1 s.1
  let c := den u.2 v.2 t.1 r.1
  let d := num u.2 v.2 t.1
  a*d ≠ c*b ∨
  if a = 0 then (if c = 0 then b ≠ 0 ∨ d ≠ 0 else ok c (scaled u v r s t c d))
  else ok a (scaled u v r s t a b)

instance (u v r s t : T) : Decidable (check u v r s t) := by
  unfold check
  dsimp only
  infer_instance

def cert (u : T) : Prop :=
  ∀ v ∈ opts, ∀ r ∈ opts, ∀ s ∈ opts, ∀ t ∈ opts, check u v r s t

instance (u : T) : Decidable (cert u) := by
  unfold cert
  infer_instance

theorem certified : ∀ u ∈ opts, cert u := by decide +kernel
#print axioms certified

/-- Equations in the original complex plane, with no rationality assumption. -/
structure Data (o p a b c d e f g h j : Point) (u v r s t : T) : Prop where
  o0 : cx o = 0
  p10 : cx p = 10
  ub : 2*(cx b - 10) = η u.1 * (cx a - 10)
  uc : 2*(cx c - 10) = η u.2 * (cx a - 10)
  ve : 2*(cx e - 10) = η v.1 * (cx d - 10)
  vf : 2*(cx f - 10) = η v.2 * (cx d - 10)
  rd : 2*cx d = η r.1 * cx a
  rg : 2*cx g = η r.2 * cx a
  se : 2*cx e = η s.1 * cx b
  sh : 2*cx h = η s.2 * cx b
  tf : 2*cx f = η t.1 * cx c
  tj : 2*cx j = η t.2 * cx c

private theorem row {x y b e : ℂ} {u v r s : G}
    (h₁ : 2*(b-10) = η u * (x-10))
    (h₂ : 2*(e-10) = η v * (y-10))
    (h₃ : 2*y = η r * x) (h₄ : 2*e = η s * b) :
    η (den u v s r) * x = η (num u v s) := by
  simp only [den, num, map_sub, map_mul, map_ofNat]
  linear_combination -(η s)*h₁ + 2*h₂ + (η v)*h₃ - 2*h₄

private theorem coord_x {x b : ℂ} {u D N : G}
    (eq : η D * x = η N)
    (h : 2*(b-10) = η u * (x-10)) :
    η (20 * (2-u) * D + 2 * u * N) = 4 * η D * b := by
  simp only [map_add, map_mul, map_sub, map_ofNat]
  linear_combination -2*(η D)*h - 2*(η u)*eq

private theorem coord_y {x y e : ℂ} {v r D N : G}
    (eq : η D * x = η N) (hd : 2*y = η r*x)
    (h : 2*(e-10) = η v * (y-10)) :
    η (20 * (2-v) * D + v * r * N) = 4 * η D * e := by
  simp only [map_add, map_mul, map_sub, map_ofNat]
  linear_combination -2*(η D)*h - (η D)*(η v)*hd - (η v)*(η r)*eq

variable {o p a b c d e f g h j : Point} {u v r s t : T} {D N : G}

private theorem scaled_eq (z : Data o p a b c d e f g h j u v r s t)
    (eq : η D * cx a = η N) :
    (scaled u v r s t D N).image η =
      ({o,p,a,b,c,d,e,f,g,h,j} : Finset Point).image (fun x => 8 * η D * cx x) := by
  have hx := coord_x eq z.ub
  have hy := coord_x eq z.uc
  have he := coord_y eq z.rd z.ve
  have hf := coord_y eq z.rd z.vf
  have h1 (k : G) (y : Point) (hh : 2 * cx y = η k * cx a) :
      η (4*k*N) = 8 * η D * cx y := by
    rw [map_mul, map_mul, map_ofNat, ← eq]
    linear_combination -4*(η D)*hh
  have h2 (k : G) (x y : Point) (m : G) (hm : η m = 4*η D*cx x)
      (hh : 2 * cx y = η k * cx x) : η (k*m) = 8 * η D * cx y := by
    rw [map_mul, hm]
    linear_combination -4*(η D)*hh
  unfold scaled
  dsimp only
  simp only [image_insert, image_singleton, z.o0, z.p10, map_zero, h1 _ _ z.rd, h1 _ _ z.rg,
    h2 _ _ _ _ hx z.sh, h2 _ _ _ _ hy z.tj, map_mul η 2, map_mul η 80, map_mul η 8,
    hx,hy,he,hf, map_ofNat, ← eq]
  ring_nf

private theorem finish_case {P : Finset Point} {V : Finset G} (hn : P.card = 11)
    (hc : Compatible (squares P)) (hd : D ≠ 0)
    (him : V.image η = P.image (fun x => 8 * η D * cx x)) (hv : ok D V) :
    ∃ B, IsSeed B ∧ B.map liftPoint ⊆ P := by
  have hd' : η D ≠ 0 := fun h => hd (GaussianInt.toComplex_eq_zero.mp h)
  have hn8 : 8 * η D ≠ 0 := mul_ne_zero (by norm_num) hd'
  have hi : Function.Injective (fun x => 8 * η D * cx x) :=
    fun _ _ h => cx_inj (mul_left_cancel₀ hn8 h)
  have hi' : Function.Injective η := fun _ _ h => GaussianInt.toComplex_inj.mp h
  have eq := congrArg Finset.card him
  rw [card_image_of_injective _ hi, card_image_of_injective _ hi', hn] at eq
  have hm (w : G) (hw : w ∈ V) : ∃ q ∈ P, η w = 8 * η D * cx q := by
    have h := mem_image_of_mem η hw
    rw [him] at h
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    exact ⟨q,hq,he.symm⟩
  have sub (B : Finset (Pt ℤ)) (he : embeds (8*D) V B) : B.map liftPoint ⊆ P := by
    apply seed_subset
    intro x hx
    obtain ⟨q,hq,h⟩ := hm _ (he x hx)
    rw [map_mul,map_mul,map_ofNat,mul_comm] at h
    exact ⟨q,hq,mul_left_cancel₀ hn8 h⟩
  rcases hv with h | h | h | h | h | h
  · exact (h eq).elim
  · exact ⟨seedA, Or.inl rfl, sub seedA h⟩
  · exact ⟨seedB, Or.inr (Or.inl rfl), sub seedB h⟩
  · exact ⟨seedC, Or.inr (Or.inr (Or.inl rfl)), sub seedC h⟩
  · exact ⟨seedD, Or.inr (Or.inr (Or.inr rfl)), sub seedD h⟩
  · exfalso
    apply badSeed_impossible hc
    intro x hx
    obtain ⟨q,hq,he⟩ := hm _ (h x hx)
    rw [map_mul,map_mul,map_ofNat,mul_comm] at he
    refine ⟨q,hq,mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hd') ?_⟩
    rw [he]
    ring

private theorem checked_solution (z : Data o p a b c d e f g h j u v r s t)
    (hv : check u v r s t)
    (hn : ({o,p,a,b,c,d,e,f,g,h,j} : Finset Point).card = 11)
    (hc : Compatible (squares {o,p,a,b,c,d,e,f,g,h,j})) :
    ∃ B, IsSeed B ∧ B.map liftPoint ⊆ ({o,p,a,b,c,d,e,f,g,h,j} : Finset Point) := by
  have h₁ := row z.ub z.ve z.rd z.se
  have h₂ := row z.uc z.vf z.rd z.tf
  unfold check at hv
  dsimp only at hv
  rcases hv with hbad | hv
  · exfalso
    apply hbad
    apply GaussianInt.toComplex_inj.mp
    rw [map_mul, map_mul, ← h₁, ← h₂]
    ring
  split at hv
  · rename_i ha
    split at hv
    · rename_i hc'
      have h₃ := GaussianInt.toComplex_eq_zero.mp
        (show η (num u.1 v.1 s.1) = 0 by rw [← h₁, ha, map_zero, zero_mul])
      have h₄ := GaussianInt.toComplex_eq_zero.mp
        (show η (num u.2 v.2 t.1) = 0 by rw [← h₂, hc', map_zero, zero_mul])
      exact (hv.elim (fun h => h h₃) (fun h => h h₄)).elim
    · exact finish_case hn hc (by assumption) (scaled_eq z h₂) hv
  · exact finish_case hn hc (by assumption) (scaled_eq z h₁) hv

end Kurz.Triple

namespace Kurz
open Finset Triple
theorem classify_eleven {o p a b c d e f g h j : Point}
    (ho : cx o = 0) (hp : cx p = 10)
    (h₀ : IsSquare {p,a,b,c}) (h₁ : IsSquare {p,d,e,f}) (h₂ : IsSquare {o,a,d,g})
    (h₃ : IsSquare {o,b,e,h}) (h₄ : IsSquare {o,c,f,j})
    (hn : ({o,p,a,b,c,d,e,f,g,h,j} : Finset Point).card = 11)
    (hc : Compatible (squares {o,p,a,b,c,d,e,f,g,h,j})) :
    ∃ B, IsSeed B ∧ B.map liftPoint ⊆ ({o,p,a,b,c,d,e,f,g,h,j} : Finset Point) := by
  obtain ⟨u,hu,hb,hc'⟩ := six h₀
  obtain ⟨v,hv,he,hf⟩ := six h₁
  obtain ⟨r,hr,hd,hg⟩ := six h₂
  obtain ⟨s,hs,he',hh⟩ := six h₃
  obtain ⟨t,ht,hf',hj⟩ := six h₄
  simp only [hp] at hb hc' he hf
  simp only [ho, sub_zero] at hd hg he' hh hf' hj
  exact checked_solution ⟨ho,hp,hb,hc',he,hf,hd,hg,he',hh,hf',hj⟩
    (certified u hu v hv r hr s hs t ht) hn hc

#print axioms classify_eleven
end Kurz
