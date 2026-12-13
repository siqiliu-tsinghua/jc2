module

public import J2.Poles.Split

/-!
# A list of specified contributions with every remaining pole silent

The witness assigns the value to the actual root. The root at zero
remains in the last piece, so every division is between positive degrees.
-/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {P Q B R : Plane K}
  {f : Polynomial K} {r m i N : ℕ} {xs : List K}

def Silent (P Q : Plane K) (r k N i : ℕ) (z : K) :=
  ∀ v, Value (center z P) (center z Q) (r*k) N i v → v = 0

theorem Piece.gather (h : Piece P Q B R (r*m) N)
    (hb : border B = f^r) (hf : f.Monic) (hd : f.natDegree = m) (hz : f.IsRoot 0)
    (hr : 0 < r) (hi : i < N) (hs : (0 :: xs).Nodup)
    (hl : ∀ z ∈ xs, 0 < f.rootMultiplicity z)
    (other : ∀ z, 0 < f.rootMultiplicity z → z ∉ xs → Silent P Q r (f.rootMultiplicity z) N i z) :
    ∃ w : K → K, (xs.map w).sum = entry R i (r*m-1) ∧
      ∀ z ∈ xs, Value (center z P) (center z Q) (r*f.rootMultiplicity z) N i (w z) := by
  classical
  induction xs generalizing m B R f with
  | nil =>
    refine ⟨fun _ => 0,?_,by simp⟩
    have hm := (rootMultiplicity_pos hf.ne_zero).mpr hz
    have h₀ := order_le_degree f 0
    rw [List.map_nil,List.sum_nil]
    by_contra hn
    obtain ⟨z,k,U,V,hk,_,he,_,hw,hU,hv⟩ := h.local_pole (Nat.mul_pos hr (by omega)) hi
      (Ne.symm hn)
    rw [hb,order_pow hf.ne_zero] at he
    subst k
    exact hv (other z (Nat.pos_of_mul_pos_left hk) (by simp) _ ⟨_,_,hw,hU,rfl⟩)
  | cons z xs ih =>
    have hk := hl z (by simp)
    have hn : z ≠ 0 := by intro h; subst z; simp at hs
    have hm : f.rootMultiplicity z < m := by
      rw [← hd]
      apply (order_le_degree f z).lt_of_ne
      intro he
      obtain ⟨a,ha,hf'⟩ := full_multiplicity hf.ne_zero rfl he
      rw [IsRoot,hf'] at hz
      simp [ha,hn] at hz
    obtain ⟨g,U,V,v,gm,gd,gu,he,hw,hU,hv,ht⟩ := h.at_root hb hf hd rfl hr hk hm hi
    have hg : g.IsRoot 0 := by
      rw [IsRoot,he,eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hz
      exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by simp [hn]))
    have h₂ (y : K) (hy : y ≠ z) : g.rootMultiplicity y = f.rootMultiplicity y := by
      conv_rhs => rw [he]
      rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) gm.ne_zero),
        rootMultiplicity_eq_zero (p := (X-C z)^f.rootMultiplicity z)
          (by simp [IsRoot,sub_ne_zero.mpr hy]),zero_add]
    have h₃ (y : K) (hy : y ∈ xs) : y ≠ z :=
      fun e => (List.nodup_cons.mp (List.nodup_cons.mp hs).2).1 (e ▸ hy)
    have hs' : (0 :: xs).Nodup := List.nodup_cons.mpr
      ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons_of_mem _ e),
        (List.nodup_cons.mp (List.nodup_cons.mp hs).2).2⟩
    obtain ⟨w,h₄,h₅⟩ := ih hw hU gm gd hg hs'
      (fun y hy => by rw [h₂ y (h₃ y hy)]; exact hl _ (List.mem_cons_of_mem _ hy))
      (by
        intro y hy hl'
        have hn' : y ≠ z := by
          rintro rfl
          exact gu ((rootMultiplicity_pos gm.ne_zero).mp hy)
        rw [h₂ y hn'] at hy ⊢
        exact other y hy (by simp [hn',hl']))
    refine ⟨fun y => if y = z then v else w y,?_,?_⟩
    · rw [List.map_cons,List.sum_cons,ite_eq_left rfl,ht,← h₄]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun y hy => ite_eq_right (h₃ y hy))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · simpa using hv
      · simp only [ite_eq_right (h₃ y hy),← h₂ y (h₃ y hy)]
        exact h₅ _ hy

end J2.Residue
