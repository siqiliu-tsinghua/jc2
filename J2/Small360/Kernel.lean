module

public import J2.Small360.Signals
public import J2.MomentOrder.Ceiling

/-! # The outer moment tests and their interpolation kernel -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

open Cluster Opposite
variable {K : Type*} [Field K] {P Q R U V H W T : Plane K} {z J t u w : K} {f L g : K[X]}
    {D c B v a b k m n i j : ℕ}
variable {A l r : ℕ} {path : Sieve.Route}
variable [CharZero K] [IsAlgClosed K]
variable {G : Plane K} {d : ℕ} {w' : K → K}

omit [CharZero K] [IsAlgClosed K] in
theorem interp_nonzero {s : Finset K} (h : InitialMoments s w' d)
    (hz : z ∈ s) (hw : w' z ≠ 0) :
    (interp s w' 0).natDegree + d < s.card := by
  have hn : interp s w' 0 ≠ 0 := by
    intro he
    have ht := interp_eval (w := w') hz
    rw [he,eval_zero] at ht
    exact mul_ne_zero hw (nodes_simple hz) ht.symm
  have hd : (interp s w' d).natDegree ≤ s.card-1 := by
    refine natDegree_sum_le_of_forall_le _ _ (fun z hz => ?_)
    apply (natDegree_C_mul_le _ _).trans
    rw [nodes_degree,Finset.card_erase_of_mem hz]
  rw [← interp_shift h,natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow] at hd
  have := Finset.card_pos.mpr (show s.Nonempty from ⟨z,hz⟩)
  omega

namespace Frame
variable (h : Frame P Q R f J D c B a v)
include h

omit [CharZero K] in
theorem decompose (hi : i < 512) (hw : AtIndex P (G*Q) (2*B) 512 i t) :
    ∃ q : K → K, (∑ z ∈ f.roots.toFinset, q z) = t ∧
      ∀ z ∈ f.roots.toFinset, Value (center z P) (center z (G*Q)) 10 512 i (q z) := by
  obtain ⟨q,he,hq⟩ := AtIndex.root_sum (r := 2) (m := B) hw (c := 1)
    (by rw [map_one,one_mul,h.data.first]) one_ne_zero h.data.monic h.data.degree
    (by decide) (by have := h.setup.level; omega) hi
  refine ⟨q,he,?_⟩
  intro z hz
  have ht := hq z ((mem_roots h.data.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
  rw [h.order hz] at ht
  exact ht

omit [CharZero K] in
theorem below (hi : i < 512) (hw : ∀ z ∈ f.roots.toFinset, Note P Q z i (w' z))
    (hj : j < i) (ht : AtIndex P (G*Q) (2*B) 512 j t) : t = 0 := by
  obtain ⟨q,he,hq⟩ := h.decompose (hj.trans hi) ht
  rw [← he]
  exact Finset.sum_eq_zero fun z hz => (hw z hz).early hj (hq z hz)

theorem test (hi : i = 6*a+6*v ∧ d = B/5-1 ∨ i = 6*a+7*v ∧ d = B/5)
    (hw : ∀ z ∈ f.roots.toFinset, Note P Q z i (w' z)) (hj : j < d) :
    AtIndex P (vertical (X^j)*Q) (2*B) 512 i 0 := by
  have hc := h.setup
  rcases hc with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
  · refine MomentOrder.top_test h.data.table (by decide) (by decide) h.data.source (by decide)
      (E' := 480) rfl (F' := 720) rfl (by decide) (natDegree_X_pow j) (monic_X_pow j)
      (by omega) ?_
    intro p hp l hl
    exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => h.below (by omega) hw (by omega)⟩
  · refine MomentOrder.top_test h.data.table (by decide) (by decide) h.data.source (by decide)
      (E' := 720) rfl (F' := 1080) rfl (by decide) (natDegree_X_pow j) (monic_X_pow j)
      (by omega) ?_
    intro p hp l hl
    exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => h.below (by omega) hw (by omega)⟩

  refine MomentOrder.top_test h.data.table (by decide) (by decide) h.data.source (by decide)
    (E' := 260) rfl (F' := 390) rfl (by decide) (natDegree_X_pow j) (monic_X_pow j)
    (by omega) ?_
  intro p hp l hl
  exact ⟨X^p,monic_X_pow _,natDegree_X_pow _,fun _ => h.below (by omega) hw (by omega)⟩

theorem kernel (hi : i = 6*a+6*v ∧ d = B/5-1 ∨ i = 6*a+7*v ∧ d = B/5)
    (hw : ∀ z ∈ f.roots.toFinset, Note P Q z i (w' z)) :
    InitialMoments f.roots.toFinset w' d := by
  intro j hj
  obtain ⟨q,he,hq⟩ := h.decompose (by have := h.setup; unfold Setup at this; omega)
    (h.test hi hw hj)
  rw [← he]
  exact Finset.sum_congr rfl fun z hz => by
    simpa only [border_vertical,eval_X_pow] using ((hw z hz).read (hq z hz)).symm

end Frame

end J2.Small360
