module

public import J2.Residue.Two

/-! # Decomposing a finite residue over a complete list of distinct centers -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q B R : Plane K} {f : Polynomial K}
  {r m N i : ℕ} {xs : List K} {c v : K}

theorem Piece.all_roots (h : Piece P Q B R (r*m) N)
    (hb : border B = f^r) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i < N) (hs : xs.Nodup)
    (hl : ∀ z ∈ xs, 0 < f.rootMultiplicity z)
    (ht : (xs.map (fun z => f.rootMultiplicity z)).sum = m) :
    ∃ w : K → K, (xs.map w).sum = entry R i (r*m-1) ∧
      ∀ z ∈ xs, Value (center z P) (center z Q) (r*f.rootMultiplicity z) N i (w z) := by
  classical
  induction xs generalizing m B R f with
  | nil => simp at ht; omega
  | cons z xs ih =>
    have hk := hl z (by simp)
    have h₁ := List.nodup_cons.mp hs
    rw [List.map_cons,List.sum_cons] at ht
    by_cases hn : xs = []
    · subst xs
      simp at ht
      have he : f = (X-C z)^m := by
        apply eq_of_monic_of_dvd_of_natDegree_le ((monic_X_sub_C _).pow _) hf
        · exact (le_rootMultiplicity_iff hf.ne_zero).mp ht.ge
        simp [hd]
      rw [he,← pow_mul,mul_comm m r] at hb
      refine ⟨fun _ => entry R i (r*m-1),by simp,?_⟩
      intro a ha
      rw [List.mem_singleton.mp ha,ht]
      exact h.centered (Nat.mul_pos hr hm) hb _
    have hu : 0 < (xs.map (fun y => f.rootMultiplicity y)).sum := by
      obtain ⟨y,ys,he⟩ := List.exists_cons_of_ne_nil hn
      rw [he,List.map_cons,List.sum_cons]
      exact Nat.add_pos_left (hl y (by simp [he])) _
    have hm' : f.rootMultiplicity z < m := by omega
    obtain ⟨g,U,V,u,gm,gd,_,he,hw,hU,hv,hv'⟩ := h.at_root hb hf hd rfl hr hk hm' hi
    have h₂ (y : K) (hy : y ∈ xs) : y ≠ z := by rintro rfl; exact h₁.1 hy
    have h₃ (y : K) (hy : y ∈ xs) : g.rootMultiplicity y = f.rootMultiplicity y := by
      conv_rhs => rw [he,rootMultiplicity_mul
        (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) gm.ne_zero),
        rootMultiplicity_eq_zero (p := (X-C z)^f.rootMultiplicity z)
          (by simp [IsRoot,sub_ne_zero.mpr (h₂ y hy)]),zero_add]
    have heq := List.map_congr_left (l := xs) h₃
    obtain ⟨w,h₄,h₅⟩ := ih hw hU gm gd (by omega) h₁.2
      (fun y hy => by rw [h₃ y hy]; exact hl _ (List.mem_cons_of_mem _ hy))
      (by rw [heq]; omega)
    refine ⟨fun y => if y = z then u else w y,?_,?_⟩
    · rw [List.map_cons,List.sum_cons,ite_eq_left rfl,hv',← h₄]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun y hy => ite_eq_right (h₂ y hy))
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simpa using hv
    · simp only [ite_eq_right (h₂ y hy),← h₃ y hy]
      exact h₅ _ hy

theorem AtIndex.all_roots (h : AtIndex P Q (r*m) N i v)
    (hb : border P = C c*f^r) (hc : c ≠ 0) (hf : f.Monic) (hd : f.natDegree = m)
    (hr : 0 < r) (hm : 0 < m) (hi : i < N) (hs : xs.Nodup)
    (hl : ∀ z ∈ xs, 0 < f.rootMultiplicity z)
    (ht : (xs.map (fun z => f.rootMultiplicity z)).sum = m) :
    ∃ w : K → K, (xs.map w).sum = v ∧
      ∀ z ∈ xs, Value (center z P) (center z Q) (r*f.rootMultiplicity z) N i (w z) := by
  obtain ⟨B,R,hu,rfl⟩ := h
  have he := hu.border_of_degree (by omega) (hf.pow r) (by rw [natDegree_pow,hd]) hc hb
  exact hu.all_roots he hf hd hr hm hi hs hl ht

end J2.Residue
