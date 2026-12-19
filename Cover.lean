import Kurz13
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Kurz
open Finset

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

noncomputable section
namespace Cover

private abbrev V := Finset Point

private def PairwiseR (R : V → V → Prop) (A : Family) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y

private def hits (L : V → V → Prop) [DecidableRel L] (A B : Family) : Family :=
  A.filter fun x => 0 < (B.filter (L x)).card

private def w (L : V → V → Prop) [DecidableRel L] (A B : Family) : ℕ :=
  ∑ x ∈ A, (B.filter (L x)).card

private theorem w_sym {L : V → V → Prop} [DecidableRel L]
    (ls : ∀ X Y, L X Y → L Y X) (A B : Family) :
    w L A B = w L B A := by
  have hh (x : V) (T : Family) :
      (T.filter (L x)).card = ∑ y ∈ T, if L x y then 1 else 0 := by
    rw [← sum_filter, ← card_eq_sum_ones]
  unfold w
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : L x y
  · simp [h, ls x y h]
  · have hn : ¬ L y x := fun e => h (ls y x e)
    simp [h, hn]

private theorem w_union {L : V → V → Prop} [DecidableRel L]
    {A B : Family} (h : Disjoint A B) (C : Family) :
    w L (A ∪ B) C = w L A C + w L B C := by
  unfold w
  exact sum_union h

private theorem w_union' {L : V → V → Prop} [DecidableRel L]
    (ls : ∀ X Y, L X Y → L Y X)
    {A B : Family} (h : Disjoint A B) (C : Family) :
    w L C (A ∪ B) = w L C A + w L C B := by
  rw [w_sym ls C, w_union h, w_sym ls A, w_sym ls B]

private theorem w_bound {L : V → V → Prop} [DecidableRel L]
    (ls : ∀ X Y, L X Y → L Y X) (A B : Family) :
    w L A B ≤ (hits L A B).card * (hits L B A).card := by
  have he : w L A B = ∑ x ∈ hits L A B, (B.filter (L x)).card := by
    symm
    exact sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)
  rw [he]
  apply count_cap
  intro x hx
  apply card_le_card
  intro y hy
  obtain ⟨hyb, hxy⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hyb, card_pos.mpr ⟨x,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ls x y hxy⟩⟩⟩

/-- At most four edges can join the pairs when no vertex meets both other pairs. -/
private theorem products (a b c d e f : ℕ)
    (h₁ : a + b ≤ 2) (h₂ : c + d ≤ 2) (h₃ : e + f ≤ 2) :
    a * c + b * e + d * f ≤ 4 := by
  calc
    _ ≤ a * c + (2 - a) * e + (2 - c) * (2 - e) := by
      exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_right _ (by omega)))
        (Nat.mul_le_mul (by omega) (by omega))
    _ ≤ 4 := by
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      have hc : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      have he : e = 0 ∨ e = 1 ∨ e = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
        rcases he with rfl | rfl | rfl <;> decide

private def ClosedR (R : V → V → Prop) (S : Family) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, R x y

private def UniqueR (F : Family) (R : V → V → Prop) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, R x y → R x z → y = z

private theorem take_pair {F D : Family} {R : V → V → Prop}
    (rs : ∀ X Y, R X Y → R Y X) (ri : ∀ X, ¬ R X X)
    (hu : UniqueR F R) (hd : D ⊆ F) (hp : 0 < D.card) (hc : ClosedR R D) :
    ∃ A ⊆ D, A.card = 2 ∧ PairwiseR R A ∧ ClosedR R (D \ A) := by
  obtain ⟨x, hx⟩ := card_pos.mp hp
  obtain ⟨y, hy, hxy⟩ := hc x hx
  have hne : x ≠ y := by rintro rfl; exact ri _ hxy
  have hs : ({x,y} : Family) ⊆ D := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  refine ⟨{x,y}, hs, card_pair hne, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · exact hxy
    · exact rs _ _ hxy
    · exact (huv rfl).elim
  · intro u h
    obtain ⟨hud, hnu⟩ := mem_sdiff.mp h
    obtain ⟨v, hvd, huv⟩ := hc u hud
    refine ⟨v, mem_sdiff.mpr ⟨hvd, ?_⟩, huv⟩
    intro hv
    apply hnu
    simp only [mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inr (hu _ (hd hvd) _ (hd hud) _ (hd hy) (rs _ _ huv) hxy)
    · exact Or.inl (hu _ (hd hvd) _ (hd hud) _ (hd hx) (rs _ _ huv) (rs _ _ hxy))

private theorem get_pairs {F S : Family} {R : V → V → Prop}
    (rs : ∀ X Y, R X Y → R Y X) (ri : ∀ X, ¬ R X X)
    (hu : UniqueR F R) (hs : S ⊆ F) (hn : S.card = 6) (hc : ClosedR R S) :
    ∃ A B C : Family, S = A ∪ B ∪ C ∧ A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      PairwiseR R A ∧ PairwiseR R B ∧ PairwiseR R C := by
  obtain ⟨A, ha, ha2, hra, he⟩ := take_pair rs ri hu hs (by omega) hc
  have hed : S \ A ⊆ F := fun _ h => hs (mem_sdiff.mp h).1
  have hen : (S \ A).card = 4 := by rw [card_sdiff_of_subset ha, hn, ha2]
  obtain ⟨B, hb, hb2, hrb, hg⟩ := take_pair rs ri hu hed (by omega) he
  have hgd : (S \ A) \ B ⊆ F := fun _ h => hed (mem_sdiff.mp h).1
  have hgn : ((S \ A) \ B).card = 2 := by rw [card_sdiff_of_subset hb, hen, hb2]
  obtain ⟨C, hc', hc2, hrc, _⟩ := take_pair rs ri hu hgd (by omega) hg
  have ceq := eq_of_subset_of_card_le hc' (by omega)
  refine ⟨A, B, C, ?_, ha2, hb2, hc2, (subset_sdiff.mp hb).2.symm,
    (subset_sdiff.mp (subset_sdiff.mp hc').1).2.symm, (subset_sdiff.mp hc').2.symm,
    hra, hrb, hrc⟩
  rw [union_assoc, ceq, union_sdiff_of_subset hb, union_sdiff_of_subset ha]

private def Good (F : Family) (R L : V → V → Prop) : Prop :=
  ∃ T ⊆ F, T.card = 3 ∧ (∀ A ∈ F \ T, ∀ B ∈ F \ T, ¬ R A B) ∧
    ∃ A ∈ T, ∃ B ∈ T, ∃ C ∈ T, B ≠ C ∧ L A B ∧ L A C

/-- A path meeting each matched pair once gives the required three vertices. -/
private theorem hit_count {F S A B C : Family} {R L : V → V → Prop} [DecidableRel L]
    (hu : UniqueR F R) (hs : S ⊆ F)
    (hp : ∀ x ∈ F, ∀ y ∈ F, R x y → x ∈ S)
    (hun : S = A ∪ B ∪ C) (ha2 : A.card = 2)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (hra : PairwiseR R A) (hrb : PairwiseR R B) (hrc : PairwiseR R C)
    (hbad : ¬ Good F R L) :
    (hits L A B).card + (hits L A C).card ≤ 2 := by
  have hd : Disjoint (hits L A B) (hits L A C) := by
    apply disjoint_left.mpr
    intro x hxb hxc
    obtain ⟨hxa, hy⟩ := mem_filter.mp hxb
    obtain ⟨y, hy⟩ := card_pos.mp hy
    obtain ⟨hyb, hxy⟩ := mem_filter.mp hy
    obtain ⟨z, hz⟩ := card_pos.mp (mem_filter.mp hxc).2
    obtain ⟨hzc, hxz⟩ := mem_filter.mp hz
    have nxy : x ≠ y := by rintro rfl; exact disjoint_left.mp hab hxa hyb
    have nxz : x ≠ z := by rintro rfl; exact disjoint_left.mp hac hxa hzc
    have nyz : y ≠ z := by rintro rfl; exact disjoint_left.mp hbc hyb hzc
    let T : Family := {x, y, z}
    have xt : x ∈ T := by simp [T]
    have yt : y ∈ T := by simp [T]
    have zt : z ∈ T := by simp [T]
    have htf : T ⊆ F := by
      intro t ht
      apply hs
      rw [hun]
      simp only [T, mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> simp [hxa, hyb, hzc]
    apply hbad
    refine ⟨T, htf, card_eq_three.mpr ⟨x, y, z, nxy, nxz, nyz, rfl⟩, ?_,
      x, xt, y, yt, z, zt, nyz, hxy, hxz⟩
    intro p hpp q hqq hpq
    obtain ⟨hpf, hpt⟩ := mem_sdiff.mp hpp
    obtain ⟨hqf, hqt⟩ := mem_sdiff.mp hqq
    have helper (D : Family) (hrd : PairwiseR R D) (hpd : p ∈ D)
        (t : V) (htd : t ∈ D) (htt : t ∈ T) : False := by
      have hne : p ≠ t := by rintro rfl; exact hpt htt
      have heq := hu p hpf q hqf t (htf htt) hpq (hrd p hpd t htd hne)
      exact hqt (heq.symm ▸ htt)
    have hps := hp p hpf q hqf hpq
    rw [hun, mem_union, mem_union] at hps
    rcases hps with (hpa | hpb) | hpc
    · exact helper A hra hpa x hxa xt
    · exact helper B hrb hpb y hyb yt
    · exact helper C hrc hpc z hzc zt
  rw [← card_union_of_disjoint hd, ← ha2]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

private theorem no_within {A : Family} {R L : V → V → Prop} [DecidableRel L]
    (li : ∀ X, ¬ L X X) (excl : ∀ X Y, R X Y → ¬ L X Y)
    (hra : PairwiseR R A) : w L A A = 0 := by
  apply sum_eq_zero
  intro x hx
  by_contra h
  obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hya, hxy⟩ := mem_filter.mp hy
  by_cases hne : x = y
  · subst y
    exact li _ hxy
  exact excl x y (hra x hx y hya hne) hxy

private theorem internal_bound {F S : Family} {R L : V → V → Prop} [DecidableRel L]
    (rs : ∀ X Y, R X Y → R Y X) (ri : ∀ X, ¬ R X X)
    (ls : ∀ X Y, L X Y → L Y X) (li : ∀ X, ¬ L X X)
    (excl : ∀ X Y, R X Y → ¬ L X Y)
    (hu : UniqueR F R) (hs : S ⊆ F) (hn : S.card = 6) (hc : ClosedR R S)
    (hp : ∀ x ∈ F, ∀ y ∈ F, R x y → x ∈ S)
    (hbad : ¬ Good F R L) : w L S S ≤ 8 := by
  obtain ⟨A, B, C, he, ha2, hb2, hc2, hab, hac, hbc, hra, hrb, hrc⟩ :=
    get_pairs rs ri hu hs hn hc
  have h1 := hit_count hu hs hp he ha2 hab hac hbc hra hrb hrc hbad
  have he' : S = B ∪ A ∪ C := by rw [he, union_comm B A]
  have he'' : S = C ∪ A ∪ B := by rw [he, union_comm (A ∪ B), union_assoc]
  have h2 := hit_count hu hs hp he' hb2 hab.symm hbc hac hrb hra hrc hbad
  have h3 := hit_count hu hs hp he'' hc2 hac.symm hbc.symm hab hrc hra hrb hbad
  have h4 := products _ _ _ _ _ _ h1 h2 h3
  have hab' := w_bound ls A B
  have hac' := w_bound ls A C
  have hbc' := w_bound ls B C
  have hdis := disjoint_union_left.mpr ⟨hac, hbc⟩
  rw [he, w_union hdis, w_union hab, w_union' ls hdis, w_union' ls hdis, w_union' ls hdis,
    w_union' ls hab, w_union' ls hab, w_union' ls hab,
    no_within li excl hra, no_within li excl hrb, no_within li excl hrc,
    w_sym ls B A, w_sym ls C A, w_sym ls C B]
  omega

end Cover
open Cover

/-- A matching of three missing edges on eight vertices has a transversal
    carrying a length-two path of L-edges under the prescribed degrees. -/
theorem cover_matching (F : Family) (R L : Finset Point → Finset Point → Prop)
    [DecidableRel R] [DecidableRel L]
    (hF : F.card = 8)
    (rs : ∀ X Y, R X Y → R Y X) (ri : ∀ X, ¬ R X X)
    (ls : ∀ X Y, L X Y → L Y X) (li : ∀ X, ¬ L X X)
    (excl : ∀ X Y, R X Y → ¬ L X Y)
    (hr : ∀ X ∈ F, (F.filter (R X)).card ≤ 1)
    (ht : ∑ X ∈ F, (F.filter (R X)).card = 6)
    (hl : ∀ X ∈ F, (F.filter (L X)).card = (F.filter (R X)).card + 1) :
    ∃ T ⊆ F, T.card = 3 ∧ (∀ A ∈ F \ T, ∀ B ∈ F \ T, ¬ R A B) ∧
      ∃ A ∈ T, ∃ B ∈ T, ∃ C ∈ T, B ≠ C ∧ L A B ∧ L A C := by
  let S := hits R F F
  have hs : S ⊆ F := filter_subset _ _
  have hu : UniqueR F R := by
    intro x hx y hy z hz hxy hxz
    exact card_le_one.mp (hr x hx) y (mem_filter.mpr ⟨hy, hxy⟩)
      z (mem_filter.mpr ⟨hz, hxz⟩)
  have hp : ∀ x ∈ F, ∀ y ∈ F, R x y → x ∈ S := by
    intro x hx y hy hxy
    exact mem_filter.mpr ⟨hx, card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩⟩
  have hc : ClosedR R S := by
    intro x hx
    obtain ⟨y, hy⟩ := card_pos.mp (mem_filter.mp hx).2
    obtain ⟨hyf, hxy⟩ := mem_filter.mp hy
    exact ⟨y, hp y hyf x (hs hx) (rs x y hxy), hxy⟩
  have hr' (x) (hx : x ∈ S) : (F.filter (R x)).card = 1 :=
    Nat.le_antisymm (hr x (hs hx)) (mem_filter.mp hx).2
  have hn : S.card = 6 := by
    have he : (∑ x ∈ S, (F.filter (R x)).card) = ∑ x ∈ F, (F.filter (R x)).card :=
      sum_filter_of_ne (fun _ _ h => Nat.pos_of_ne_zero h)
    rw [sum_const_nat hr', ht, Nat.mul_one] at he
    exact he
  change Good F R L
  by_contra hbad
  have hi := internal_bound rs ri ls li excl hu hs hn hc hp hbad
  have hsf : w L S F = 12 := by
    have h2 (x) (hx : x ∈ S) : (F.filter (L x)).card = 2 := by
      rw [hl x (hs hx), hr' x hx]
    unfold w
    rw [sum_const_nat h2, hn]
  have hext : w L (F \ S) S ≤ (F \ S).card * 1 := by
    apply count_cap
    intro x hx
    obtain ⟨hxf, hxs⟩ := mem_sdiff.mp hx
    have hzero : (F.filter (R x)).card = 0 := by
      by_contra he
      exact hxs (mem_filter.mpr ⟨hxf, Nat.pos_of_ne_zero he⟩)
    apply (card_le_card (filter_subset_filter (L x) hs)).trans
    rw [hl x hxf, hzero]
  have heq := w_union' (L := L) ls (disjoint_sdiff (s := S) (t := F)) S
  rw [union_sdiff_of_subset hs, hsf, w_sym ls S (F \ S)] at heq
  rw [card_sdiff_of_subset hs, hF, hn] at hext
  omega

#print axioms cover_matching

end
end Kurz

