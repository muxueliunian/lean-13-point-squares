import Shapes
import Plain
import Triple
import SeedBridge

namespace Kurz
open Finset
noncomputable section

private theorem map_four {a b c d : Point} {T : Point ↪ Point}
    (hT : PreservesTurns T) (h : IsSquare {a,b,c,d}) :
    IsSquare {T a,T b,T c,T d} := by
  simpa only [map_insert,map_singleton] using square_map_turns hT h

private theorem first_two_ne {a b : Point} {l : List Point}
    (hn : (a :: b :: l).Nodup) : a ≠ b := by
  intro h
  exact (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (Or.inl h))

/-- Classify a five-square configuration by its incidence pattern,
    normalizing an ordered pair of distinct vertices in each case. -/
theorem classification : Classification := by
  intro H hf hs hc
  rcases shapes_of_five H hf hs with h | h
  · obtain ⟨a,b,c,d,z,e,f,g,h,j,hn,_,h₀,h₁,h₂,h₃,h₄⟩ := h
    obtain ⟨T,hT,ha,hb⟩ := normalize (first_two_ne hn)
    exfalso
    apply no_plain ha hb (map_four hT h₀) (map_four hT h₁)
      (map_four hT h₂) (map_four hT h₃) (map_four hT h₄)
    simpa only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, List.length_cons, List.length_nil] using
      List.toFinset_card_of_nodup (hn.map T.injective)
  · obtain ⟨o,p,a,b,c,d,e,f,g,h,j,hn,he,h₀,h₁,h₂,h₃,h₄⟩ := h
    obtain ⟨T,hT,ho,hp⟩ := normalize (first_two_ne hn)
    have hcard : ({T o,T p,T a,T b,T c,T d,T e,T f,T g,T h,T j} : Finset Point).card = 11 := by
      simpa only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, List.length_cons, List.length_nil] using
        List.toFinset_card_of_nodup (hn.map T.injective)
    rw [he] at hc ⊢
    have hc' := compatible_map_turns hT hc
    simp only [map_insert,map_singleton] at hc' ⊢
    obtain ⟨B,hB,hsub⟩ := classify_eleven ho hp (map_four hT h₀)
      (map_four hT h₁) (map_four hT h₂) (map_four hT h₃) (map_four hT h₄) hcard hc'
    exact ⟨T,B,hT,hB,hsub⟩

#print axioms classification

end
end Kurz
