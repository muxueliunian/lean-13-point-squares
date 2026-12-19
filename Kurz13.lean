import Squares
import Average
import Extensions

namespace Kurz
open Finset
noncomputable section

abbrev Family := Finset (Finset Point)

/-- Bound on the full family of real squares for each admissible set. -/
def Bound (n k : ℕ) : Prop :=
  ∀ P : Finset Point, P.card = n → Compatible (squares P) → (squares P).card ≤ k

/-- This is the unproved upper-bound direction of Conjecture 53. -/
def Conjecture53 : Prop := Bound 13 7

theorem lowerSeven : ∃ P : Finset Point, P.card = 13 ∧
    Compatible (squares P) ∧ (squares P).card = 7 :=
  ⟨examplePoints, verified_example.1, verified_example.2.2, verified_example.2.1⟩

theorem compatible_sub {F G : Family} (h : Compatible G) (hs : F ⊆ G) : Compatible F :=
  fun A ha B hb => h A (hs ha) B (hs hb)

theorem squares_erase (P : Finset Point) (p : Point) :
    squares (P.erase p) = (squares P).filter (fun A => p ∉ A) := by
  ext A
  simp only [mem_filter, mem_squares, subset_erase]
  tauto

theorem square_family (P : Finset Point) :
    ∀ A ∈ squares P, A.card = 4 ∧ A ⊆ P :=
  fun _ h => ⟨square_card (mem_squares.mp h).2, (mem_squares.mp h).1⟩

private theorem small_deletions (h12 : Bound 12 6) {P : Finset Point}
    (hn : P.card = 13) (hc : Compatible (squares P)) :
    ∀ p ∈ P, ((squares P).filter (fun A => p ∉ A)).card ≤ 6 := by
  intro p hp
  rw [← squares_erase]
  apply h12 _ (by rw [card_erase_of_mem hp, hn])
  exact compatible_sub hc (by rw [squares_erase]; exact filter_subset _ _)

/-- The published twelve-point computation is a hypothesis. -/
theorem upperEight_of_twelve (h12 : Bound 12 6) : Bound 13 8 :=
  fun P hn hc => upperEight_of_deletions hn (square_family P) (small_deletions h12 hn hc)

theorem obstacle_of_eight (h12 : Bound 12 6) {P : Finset Point}
    (hn : P.card = 13) (hc : Compatible (squares P)) (h8 : (squares P).card = 8) :
    (∀ p ∈ P, 2 ≤ ((squares P).filter fun A => p ∈ A).card) ∧
    7 ≤ (P.filter fun p => ((squares P).filter fun A => p ∈ A).card = 2).card :=
  ⟨degree_ge_two_of_eight h8 (small_deletions h12 hn hc),
    seven_degree_two_of_eight hn (square_family P) (small_deletions h12 hn hc) h8⟩

/-- A separate route that does not assume any result on twelve points.
    F marks some of the squares.  All squares of P still have to be compatible. -/
def Core (P : Finset Point) (F : Family) : Prop :=
  Compatible (squares P) ∧ F ⊆ squares P ∧ P.card = F.card + 5 ∧
  5 ≤ F.card ∧ F.card ≤ 8 ∧ ∀ p ∈ P, 2 ≤ (F.filter fun A => p ∈ A).card

private theorem overlap_le (A : Finset Point) (F : Family)
    (h : ∀ B ∈ F, (A ∩ B).card ≤ 1) : (A ∩ F.biUnion id).card ≤ F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert B F hb ih =>
    have hr := ih (fun C hC => h C (mem_insert_of_mem hC))
    have hB := h B (mem_insert_self B F)
    rw [biUnion_insert, inter_union_distrib_left, card_insert_of_notMem hb]
    exact (card_union_le _ _).trans (by simp only [id_eq]; omega)

/-- Inclusion-exclusion truncated after pair intersections. -/
theorem union_lower (F : Family) (hc : Compatible F) (hs : ∀ A ∈ F, A.card = 4) :
    9 * F.card ≤ 2 * (F.biUnion id).card + F.card ^ 2 := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert A F ha ih =>
    have hn := hs A (mem_insert_self A F)
    have hl := ih (compatible_sub hc (subset_insert _ _)) (fun B hb => hs B (mem_insert_of_mem hb))
    have ho := overlap_le A F (by
      intro B hb
      exact hc A (mem_insert_self A F) B (mem_insert_of_mem hb) (by rintro rfl; contradiction))
    have he := card_union_add_card_inter A (F.biUnion id)
    rw [biUnion_insert, id_eq, card_insert_of_notMem ha]
    nlinarith

private theorem four_need_ten {P : Finset Point}
    (hp : P.card = 9) (hc : Compatible (squares P)) (h : 4 ≤ (squares P).card) : False := by
  obtain ⟨F,hs,hf⟩ := exists_subset_card_eq h
  have hl := union_lower F (compatible_sub hc hs) fun A ha => (square_family P A (hs ha)).1
  have hu : F.biUnion id ⊆ P := by
    intro x hx
    obtain ⟨A, ha, hxa⟩ := mem_biUnion.mp hx
    exact (square_family P A (hs ha)).2 hxa
  have he := card_le_card hu
  rw [hf] at hl
  omega

private theorem trim (r : ℕ) (P : Finset Point) (F : Family)
    (hc : Compatible (squares P)) (hs : F ⊆ squares P)
    (hp : P.card = r + 5) (hf : F.card = r) (hl : 5 ≤ r) (hi : r ≤ 8) :
    ∃ Q ⊆ P, ∃ G ⊆ F, Core Q G := by
  induction r generalizing P F with
  | zero => omega
  | succ r ih =>
    by_cases hall : ∀ p ∈ P, 2 ≤ (F.filter fun A => p ∈ A).card
    · exact ⟨P, Subset.rfl, F, Subset.rfl, hc, hs, by omega, by omega, by omega, hall⟩
    push Not at hall
    obtain ⟨p, hm, hd⟩ := hall
    have hpr := card_erase_of_mem hm
    have hsmall : Compatible (squares (P.erase p)) := by
      apply compatible_sub hc
      rw [squares_erase]
      exact filter_subset _ _
    have hnum := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => p ∈ A)
    have hh : r ≤ (F.filter fun A => p ∉ A).card := by omega
    obtain ⟨G, hg, he⟩ := exists_subset_card_eq hh
    have ht : G ⊆ squares (P.erase p) := by
      rw [squares_erase]
      intro A ha
      obtain ⟨ha', hx⟩ := mem_filter.mp (hg ha)
      exact mem_filter.mpr ⟨hs ha', hx⟩
    have hr : 5 ≤ r := by
      by_contra h
      have hle := card_le_card ht
      exact four_need_ten (by omega : (P.erase p).card = 9) hsmall (by omega)
    obtain ⟨Q,hq,H,hH,hcore⟩ := ih _ _ hsmall ht (by omega) he hr (by omega)
    exact ⟨Q, hq.trans (erase_subset p P), H, hH.trans (hg.trans (filter_subset _ _)), hcore⟩

/-- Any counterexample contains a reduced subconfiguration of 5 to 8 squares. -/
theorem core_of_eight {P : Finset Point} (hp : P.card = 13)
    (hc : Compatible (squares P)) (h : 8 ≤ (squares P).card) :
    ∃ Q ⊆ P, ∃ G, Core Q G := by
  obtain ⟨F,hs,hf⟩ := exists_subset_card_eq h
  obtain ⟨Q,hq,G,_,hg⟩ := trim 8 P F hc hs hp hf (by decide) (by decide)
  exact ⟨Q,hq,G,hg⟩

#check Conjecture53
#check upperEight_of_twelve
#print axioms lowerSeven
#print axioms upperEight_of_twelve
#print axioms obstacle_of_eight
#print axioms core_of_eight

private theorem mono_sq {B P : Finset Point} (hs : B ⊆ P) : squares B ⊆ squares P := by
  intro A h
  obtain ⟨ha,hq⟩ := mem_squares.mp h
  exact mem_squares.mpr ⟨ha.trans hs,hq⟩

private theorem step {B P : Finset Point} (hc : Compatible (squares P))
    (ht : (P \ B).card ≤ 2)
    (hn : (squares B).card < (squares P).card)
    (hh : (P \ B).card ≤ 1 ∨ (squares B).card + 1 < (squares P).card) :
    ∃ p ∈ P, p ∉ B ∧ ∃ A ∈ squares (insert p B), p ∈ A := by
  by_contra h
  have hk (A : Finset Point) (ha : A ∈ squares P \ squares B) :
      1 < (P \ B).card ∧ P \ B ⊆ A := by
    obtain ⟨ha,hnA⟩ := mem_sdiff.mp ha
    obtain ⟨haP,hq⟩ := mem_squares.mp ha
    have hns : ¬ A ⊆ B := fun t => hnA (mem_squares.mpr ⟨t,hq⟩)
    obtain ⟨p,hp,hpb⟩ := Finset.not_subset.mp hns
    have h2 : 1 < (A \ B).card := by
      by_contra! hle
      apply h
      refine ⟨p,haP hp,hpb,A,mem_squares.mpr ⟨?_,hq⟩,hp⟩
      intro x hx
      by_cases hb : x ∈ B
      · exact mem_insert_of_mem hb
      · exact mem_insert.mpr (Or.inl (card_le_one.mp hle x (mem_sdiff.mpr ⟨hx,hb⟩)
          p (mem_sdiff.mpr ⟨hp,hpb⟩)))
    have he : A \ B = P \ B := eq_of_subset_of_card_le
      (by intro x hx; simp only [mem_sdiff] at *; exact ⟨haP hx.1,hx.2⟩) (by omega)
    rw [← he]
    exact ⟨h2,sdiff_subset⟩
  rcases hh with h1|h2
  · obtain ⟨A,ha,hb⟩ := exists_mem_notMem_of_card_lt_card hn
    exact (not_lt_of_ge h1) (hk A (mem_sdiff.mpr ⟨ha,hb⟩)).1
  · have ht' : 1 < (squares P \ squares B).card := by
      have he := card_le_card_sdiff_add_card (s := squares P) (t := squares B)
      omega
    obtain ⟨A,ha,D,hd,hne⟩ := one_lt_card.mp ht'
    have hle : P \ B ⊆ A ∩ D := subset_inter (hk A ha).2 (hk D hd).2
    exact (not_lt_of_ge (le_trans (card_le_card hle)
      (hc A (mem_sdiff.mp ha).1 D (mem_sdiff.mp hd).1 hne))) (hk A ha).1

private theorem insert_step {B : Finset (Pt ℤ)} {P : Finset Point}
    (hs : B.map liftPoint ⊆ P) (hc : Compatible (squares P)) (ht : (P \ B.map liftPoint).card ≤ 2)
    (hn : (squares B).card < (squares P).card)
    (hh : (P \ B.map liftPoint).card ≤ 1 ∨ (squares B).card + 1 < (squares P).card) :
    ∃ z ∈ candidates B, (insert z B).map liftPoint ⊆ P ∧ z ∉ B ∧
      Compatible (squares (insert z B)) := by
  have he : (squares (B.map liftPoint)).card = (squares B).card := by
    rw [squares_lift, card_map]
  rw [← he] at hn hh
  obtain ⟨p,hp,hpb,hA⟩ := step hc ht hn hh
  obtain ⟨z,hz,rfl⟩ := new_corner_integral hpb hA
  have hh' : (insert z B).map liftPoint ⊆ P := by
    rw [map_insert, insert_subset_iff]
    exact ⟨hp,hs⟩
  refine ⟨z,hz,hh',fun h => hpb (mem_map_of_mem liftPoint h),?_⟩
  have hv := compatible_sub hc (mono_sq hh')
  rw [squares_lift] at hv
  intro A ha D hd hne
  have h := hv (liftBlock A) (mem_map_of_mem liftBlock ha) (liftBlock D)
    (mem_map_of_mem liftBlock hd) (fun h => hne (liftBlock.injective h))
  change (A.map liftPoint ∩ D.map liftPoint).card ≤ 1 at h
  rwa [← map_inter, card_map] at h

/-- Every compatible 13-point *real* superset of a certified 11-point seed
    has at most seven squares, even when the new coordinates are arbitrary. -/
theorem upperSeven_of_seed {B : Finset (Pt ℤ)} (hb : B.card = 11 ∧ SmallTree B)
    {P : Finset Point} (hp : P.card = 13) (hc : Compatible (squares P))
    (hs : B.map liftPoint ⊆ P) : (squares P).card ≤ 7 := by
  by_contra! hbad
  have h1 : (P \ B.map liftPoint).card = 2 := by
    rw [card_sdiff_of_subset hs,card_map,hp,hb.1]
  have hB := hb.2.1
  obtain ⟨x,hx,hsub,hn,hv⟩ := insert_step hs hc (by omega) (by omega) (by omega)
  obtain ⟨hm,hrest⟩ := hb.2.2 x hx hv
  have h2 : (P \ (insert x B).map liftPoint).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_map,hp,card_insert_of_notMem hn,hb.1]
  obtain ⟨y,hy,hfin,hne,hvalid⟩ := insert_step hsub hc (by omega) (by omega) (by omega)
  have hcard := hrest y hy hvalid
  have he : (insert y (insert x B)).map liftPoint = P := by
    apply eq_of_subset_of_card_le hfin
    rw [hp,card_map,card_insert_of_notMem hne,card_insert_of_notMem hn,hb.1]
  rw [← he, squares_lift,card_map] at hbad
  omega

#print axioms upperSeven_of_seed

/-- An injective relabeling that preserves the two quarter-turn constructions. -/
def PreservesTurns (f : Point ↪ Point) : Prop :=
  ∀ a b, f (leftA a b) = leftA (f a) (f b) ∧ f (leftB a b) = leftB (f a) (f b)

def onSets (f : Point ↪ Point) : Finset Point ↪ Finset Point :=
  ⟨Finset.map f, Finset.map_injective f⟩

theorem preserves_squares {f : Point ↪ Point} (hf : PreservesTurns f) (P : Finset Point) :
    squares (P.map f) = (squares P).map (onSets f) := by
  have he (a b : Point) : onSets f (corners a b) = corners (f a) (f b) := by
    change (corners a b).map f = _
    simp [corners, map_insert, (hf a b).1, (hf a b).2]
  ext S
  rw [mem_map,mem_squares]
  constructor
  · rintro ⟨h,a,b,hab,rfl⟩
    obtain ⟨x,_,rfl⟩ := mem_map.mp (h (show a ∈ corners a b by simp [corners]))
    obtain ⟨y,_,rfl⟩ := mem_map.mp (h (show b ∈ corners (f x) b by simp [corners]))
    refine ⟨corners x y, mem_squares.mpr ⟨?_, x, y, fun e => hab (congrArg f e), rfl⟩, he x y⟩
    rw [← he] at h
    exact map_subset_map.mp h
  · rintro ⟨T,hT,rfl⟩
    obtain ⟨h,a,b,hab,rfl⟩ := mem_squares.mp hT
    exact ⟨map_subset_map.mpr h, f a, f b, fun e => hab (f.injective e), he a b⟩

def IsSeed (B : Finset (Pt ℤ)) : Prop :=
  B = seedA ∨ B = seedB ∨ B = seedC ∨ B = seedD

private theorem seed_checked {B : Finset (Pt ℤ)} (h : IsSeed B) : B.card = 11 ∧ SmallTree B := by
  rcases h with rfl | rfl | rfl | rfl
  · exact certA
  · exact certB
  · exact certC
  · exact certD

def Five (H : Family) : Prop :=
  H.card = 5 ∧ (H.biUnion id).card ≤ 11 ∧
  ∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card = 1

private theorem small_degree_ineq (S : Finset Point) (d : Point → ℕ) :
    (∑ p ∈ S, d p) * 4 ≤ (∑ p ∈ S, d p * (d p - 1)) + S.card * 6 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hsingle : d p * 4 ≤ d p * (d p - 1) + 6 := by
      by_cases h : 5 ≤ d p
      · exact le_trans (Nat.mul_le_mul_left (d p) (by omega : 4 ≤ d p - 1)) (Nat.le_add_right _ _)
      · have hc : d p = 0 ∨ d p = 1 ∨ d p = 2 ∨ d p = 3 ∨ d p = 4 := by omega
        rcases hc with h0 | h1 | h2 | h3 | h4 <;> simp_all
    rw [sum_insert hp, sum_insert hp, card_insert_of_notMem hp]
    omega

theorem core_pair_lower {Q : Finset Point} {F : Family} (hc : Core Q F) :
    F.card * 16 ≤ (∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card) + Q.card * 6 := by
  have hs : ∀ A ∈ F, A.card = 4 ∧ A ⊆ Q := fun A ha => square_family Q A (hc.2.1 ha)
  have h := small_degree_ineq Q (fun p => (F.filter (fun A => p ∈ A)).card)
  rw [degree_sum hs, ordered_intersection_sum hs, Nat.mul_assoc] at h
  exact h

theorem extract_small {Q : Finset Point} {F : Family} (hc : Core Q F) (hf : F.card ≤ 6) :
    ∃ H ⊆ F, Five H := by
  have hlow := core_pair_lower hc
  obtain ⟨hc, hF, hQ, h5, _, _⟩ := hc
  have hcomp := compatible_sub hc hF
  let f := fun A => ∑ B ∈ F.erase A, (A ∩ B).card
  have hub : ∀ A ∈ F, f A ≤ F.card - 1 := by
    intro A hA
    have h := count_cap (F.erase A) (fun B => (A ∩ B).card) 1
      (fun B hB => hcomp A hA B (mem_erase.mp hB).2 (mem_erase.mp hB).1.symm)
    rw [card_erase_of_mem hA, Nat.mul_one] at h
    exact h
  have hupper := count_cap F f (F.card - 1) hub
  change F.card * 16 ≤ (∑ A ∈ F, f A) + Q.card * 6 at hlow
  have heq : ∑ A ∈ F, f A = F.card * (F.card - 1) := by
    have hn : F.card = 5 ∨ F.card = 6 := by omega
    rcases hn with h | h <;> rw [h] at hupper ⊢ <;> omega
  have hall := cap_saturated F f (F.card - 1) hub heq
  obtain ⟨H, hH, hcard⟩ := exists_subset_card_eq h5
  refine ⟨H, hH, hcard, ?_, ?_⟩
  · have hsub : H.biUnion id ⊆ Q := by
      intro p hp
      obtain ⟨A, ha, hpa⟩ := mem_biUnion.mp hp
      exact (square_family Q A (hF (hH ha))).2 hpa
    exact (card_le_card hsub).trans (by omega)
  · intro A hA B hB hne
    have ha := hH hA
    apply cap_saturated (F.erase A) (fun C => (A ∩ C).card) 1
      (fun C hC => hcomp A ha C (mem_erase.mp hC).2 (mem_erase.mp hC).1.symm)
      _ B (mem_erase.mpr ⟨hne.symm, hH hB⟩)
    rw [card_erase_of_mem ha, Nat.mul_one]
    exact hall A ha

private theorem seven_sum {α : Type} [DecidableEq α] {S : Finset α} {f g : α → ℕ}
    (h : ∀ x ∈ S, f x ≤ g x) : ∑ x ∈ S, f x ≤ ∑ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    rw [sum_insert hx,sum_insert hx]
    exact Nat.add_le_add (h x (mem_insert_self x S)) (ih (fun y hy => h y (mem_insert_of_mem hy)))

/-- In the seven-square case, at least 20 of 21 pairs meet.
    Remove a square incident to a missing pair, if one exists. -/
private theorem drop_one {Q : Finset Point} {F : Family}
    (hc : Core Q F) (hf : F.card = 7)
    (hl : 40 ≤ ∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card) :
    ∃ X ∈ F, ∀ A ∈ F.erase X, ∀ B ∈ F.erase X, A ≠ B → (A ∩ B).card = 1 := by
  let d := fun A => ∑ B ∈ F.erase A, (A ∩ B).card
  have hsum (A : Finset Point) (T : Family) (ha : A ∈ F) (hs : T ⊆ F.erase A) :
      ∑ B ∈ T, (A ∩ B).card ≤ T.card := by
    calc
      _ ≤ ∑ _ ∈ T, (1 : ℕ) := seven_sum (by
        intro B hb
        obtain ⟨hn,hm⟩ := mem_erase.mp (hs hb)
        exact hc.1 A (hc.2.1 ha) B (hc.2.1 hm) hn.symm)
      _ = _ := by simp
  have hlow (A B : Finset Point) (ha : A ∈ F) (hb : B ∈ F)
      (hn : A ≠ B) (he : (A ∩ B).card ≠ 1) : d A ≤ 5 := by
    have hm : B ∈ F.erase A := mem_erase.mpr ⟨hn.symm,hb⟩
    have h0 := hc.1 A (hc.2.1 ha) B (hc.2.1 hb) hn
    have ht := hsum A ((F.erase A).erase B) ha (erase_subset _ _)
    rw [card_erase_of_mem hm,card_erase_of_mem ha,hf] at ht
    dsimp [d]
    rw [← sum_erase_add _ _ hm]
    omega
  obtain ⟨Y,hy⟩ := card_pos.mp (by omega : 0 < F.card)
  by_contra! h
  obtain ⟨X,hx,D,hd,hxd,he⟩ := h Y hy
  have hx' := (mem_erase.mp hx).2
  have h1 := hlow X D hx' (mem_erase.mp hd).2 hxd he
  obtain ⟨A,ha,B,hb,hn,he'⟩ := h X hx'
  have ha' := (mem_erase.mp ha).2
  have hb' := (mem_erase.mp hb).2
  have h2 := hlow A B ha' hb' hn he'
  have h3 := hlow B A hb' ha' hn.symm (by rwa [inter_comm])
  have hbx : B ∈ (F.erase X).erase A := mem_erase.mpr ⟨hn.symm,hb⟩
  let T := ((F.erase X).erase A).erase B
  have ht : ∑ Z ∈ T, d Z ≤ T.card * 6 := by
    have hs : T ⊆ F := (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
    rw [← sum_const_nat (s := T) (f := fun _ => 6) (fun _ _ => rfl)]
    exact seven_sum (fun Z hz => (hsum Z (F.erase Z) (hs hz) Subset.rfl).trans
      (by rw [card_erase_of_mem (hs hz),hf]))
  dsimp [T] at ht
  rw [card_erase_of_mem hbx,card_erase_of_mem ha,card_erase_of_mem hx',hf] at ht
  change 40 ≤ ∑ A ∈ F, d A at hl
  rw [← sum_erase_add _ _ hx', ← sum_erase_add _ _ ha, ← sum_erase_add _ _ hbx] at hl
  omega

private theorem seven_subset {Q : Finset Point} {F : Family} (hc : Core Q F) (hf : F.card = 7)
    (hl : 40 ≤ ∑ A ∈ F, ∑ B ∈ F.erase A, (A ∩ B).card) :
    ∃ H ⊆ F, Five H := by
  obtain ⟨X,hx,hh⟩ := drop_one hc hf hl
  have hs : ∀ A ∈ F, A.card = 4 ∧ A ⊆ Q := fun A ha => square_family Q A (hc.2.1 ha)
  have hx4 := (hs X hx).1
  have hdeg := sum_on_member_le hs (compatible_sub hc.1 hc.2.1) X hx
  have hsmall : ∃ x ∈ X, (F.filter fun A => x ∈ A).card ≤ 2 := by
    by_contra! h
    have ht : ∑ _ ∈ X, (3 : ℕ) ≤ ∑ x ∈ X, (F.filter fun A => x ∈ A).card :=
      seven_sum (fun x hx => h x hx)
    rw [sum_const,smul_eq_mul,hx4] at ht
    have := ht.trans hdeg
    omega
  obtain ⟨x,hxx,h2⟩ := hsmall
  have he := filter_card_add_filter_neg_card_eq_card (s := F) (fun A => x ∈ A)
  obtain ⟨H,hH,h5⟩ := exists_subset_card_eq
    (by omega : 5 ≤ (F.filter fun A => x ∉ A).card)
  have hs' : H ⊆ F.erase X := by
    intro A ha
    obtain ⟨hm,hn⟩ := mem_filter.mp (hH ha)
    exact mem_erase.mpr ⟨by rintro rfl; contradiction,hm⟩
  refine ⟨H,hs'.trans (erase_subset _ _),h5,?_,
    fun A ha B hb => hh A (hs' ha) B (hs' hb)⟩
  have hu : H.biUnion id ⊆ Q.erase x := by
    intro p hp
    obtain ⟨A,ha,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hm,hn⟩ := mem_filter.mp (hH ha)
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hp', (hs A hm).2 hp'⟩
  exact (card_le_card hu).trans (by rw [card_erase_of_mem ((hs X hx).2 hxx),hc.2.2.1,hf])

/-- A core with 5, 6 or 7 marked squares always admits the required subfamily. -/
theorem extract_le_seven {Q : Finset Point} {F : Family} (hc : Core Q F)
    (hf : F.card ≤ 7) : ∃ H ⊆ F, Five H := by
  by_cases h : F.card ≤ 6
  · exact extract_small hc h
  have hl := core_pair_lower hc
  rw [hc.2.2.1] at hl
  exact seven_subset hc (by omega) (by omega)

#print axioms extract_le_seven

/-- Remaining combinatorial lemma, only for eight marked squares on thirteen points. -/
def Extraction8 : Prop :=
  ∀ (Q : Finset Point) (F : Family), Core Q F → F.card = 8 → ∃ H ⊆ F, Five H

private theorem extract_five (hex : Extraction8) {Q : Finset Point} {F : Family}
    (hc : Core Q F) : ∃ H ⊆ F, Five H := by
  by_cases h : F.card ≤ 7
  · exact extract_le_seven hc h
  have hi := hc.2.2.2.2.1
  exact hex Q F hc (by omega)

/-- Missing geometric lemma: classify compatible five-square configurations.
    Only the coordinates in the *output* are specified. -/
def Classification : Prop :=
  ∀ (H : Family), Five H → H ⊆ squares (H.biUnion id) →
    Compatible (squares (H.biUnion id)) →
    ∃ (f : Point ↪ Point) (B : Finset (Pt ℤ)),
      PreservesTurns f ∧ IsSeed B ∧ B.map liftPoint ⊆ (H.biUnion id).map f

/-- All remaining hypotheses are displayed in the type. No twelve-point
    assumption, restriction to a grid, or external oracle is used here. -/
theorem upperSeven_of_extraction_and_classification
    (hex : Extraction8) (hcl : Classification) : Conjecture53 := by
  intro P hp hc
  by_contra! hlarge
  obtain ⟨Q,hq,F,hF⟩ := core_of_eight hp hc hlarge
  obtain ⟨H,hh,h5⟩ := extract_five hex hF
  have hhp : H ⊆ squares P := hh.trans (hF.2.1.trans (mono_sq hq))
  have hu : H.biUnion id ⊆ P := by
    intro x hx
    obtain ⟨A,ha,hx'⟩ := mem_biUnion.mp hx
    exact (mem_squares.mp (hhp ha)).1 hx'
  have hh' : H ⊆ squares (H.biUnion id) := by
    intro A ha
    refine mem_squares.mpr ⟨?_,(mem_squares.mp (hhp ha)).2⟩
    intro x hx
    exact mem_biUnion.mpr ⟨A,ha,hx⟩
  obtain ⟨f,B,hf,hB,hs⟩ := hcl H h5 hh' (compatible_sub hc (mono_sq hu))
  have hc' : Compatible (squares (P.map f)) := by
    rw [preserves_squares hf]
    intro D hd E he hn
    obtain ⟨A,ha,rfl⟩ := mem_map.mp hd
    obtain ⟨C,hc₀,rfl⟩ := mem_map.mp he
    change (A.map f ∩ C.map f).card ≤ 1
    rw [← map_inter,card_map]
    exact hc A ha C hc₀ (fun h => hn (congrArg (onSets f) h))
  have hle := upperSeven_of_seed (seed_checked hB) (by rw [card_map,hp] : (P.map f).card = 13)
    hc' (hs.trans (map_subset_map.mpr hu))
  rw [preserves_squares hf,card_map] at hle
  exact (not_lt_of_ge hle) hlarge

#print axioms preserves_squares
#print axioms upperSeven_of_extraction_and_classification
#check upperSeven_of_extraction_and_classification

end
end Kurz
