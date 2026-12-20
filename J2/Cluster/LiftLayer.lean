module

public import J2.Cluster.Adjacent
public import J2.Approx.Window

/-! # Lifting a face after an integral change of chart -/

@[expose] public section
noncomputable section
namespace J2.Cluster
open Polynomial Poles

variable {K : Type*} [Field K] {P : Plane K} {k m p q r : ℕ}

theorem lift_layer (hp : Bound (inward k 1) P (-((k:ℤ)*m)))
    (hs : Starts (focus k 1 m P) r) (D : ℤ)
    (hb : 0 < q) (hw : Bound (inward p q) (focus k 1 m P) (-((p:ℤ)*r))) :
    Layer ((p:ℤ)+q*k) q D P (q*(D-k*(m:ℤ))-p*(r:ℤ)) (col (front (focus k 1 m P) r p q)) := by
  have ht : Top (inward p q) (focus k 1 m P) (-((p:ℤ)*r)) :=
    top_of_mem hw hs.mem (by simp [wt_inward])
  have hp' : P ≠ 0 := by intro he; exact hs.nonzero (by simp [focus,he])
  obtain ⟨M,hM⟩ := top_exists (inward ((p:ℤ)+q*k) q) hp'
  obtain ⟨t,e⟩ := hM.focus_face (by simp [hb.ne']) hp (by decide)
  have hv : dir (inward (↑p+↑q*↑k) ↑q 0)
      (↑(1:ℕ)*inward (↑p+↑q*↑k) ↑q 1-↑k*inward (↑p+↑q*↑k) ↑q 0) = inward p q := by
    simp only [inward,dir_zero,dir_one,Nat.cast_one]; ring_nf
  rw [hv] at t e
  have hm := t.unique ht
  rw [inward_zero,Nat.cast_one] at hm
  rw [inward_zero,Nat.cast_one] at e
  rw [hm] at e
  have h₂ : (q:ℤ)*(D-k*m)-p*r-q*D = M := by linear_combination -hm
  exact ⟨by rw [h₂]; exact hM,by rw [h₂]; exact e.symm⟩

end J2.Cluster
