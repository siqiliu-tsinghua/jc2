module

public import J2.Orbit363.First
public import J2.Cluster.Adjacent
public import J2.Approx.Window

/-! # Returning an inner face to the original chart -/

@[expose] public section
noncomputable section
namespace J2.Orbit363
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V R G : Plane K} {f : Polynomial K}
    {z t a b J v : K} {i j k l m n d N p q D c r s M : ℕ} {w : Weight} {L : ℤ}
variable {A B T : K[X]} {α β γ δ c₀ z₁ : K} {S W : Plane K}



theorem shift_focus (hp : Bound (inward k 1) P (-((k:ℤ)*m))) (z : K) (n : ℕ) :
    let U := subst (x K) (shiftY (k+n) z) P
    Bound (inward k 1) U (-((k:ℤ)*m)) ∧
      focus k 1 m U = subst (x K) (shiftY n z) (focus k 1 m P) := by
  let U := subst (x K) (shiftY (k+n) z) P
  have hu : Bound (inward k 1) U (-((k:ℤ)*m)) :=
    hp.subst (bound_x K _) (bound_shiftY (by simp) _)
  refine ⟨hu,?_⟩
  have h₀ (W : Plane K) (hw : Bound (inward k 1) W (-((k:ℤ)*m))) :
      x K^(k*m)*focus k 1 m W = zoom k 1 W := by
    rw [zoom_eq (m := k*m) (by rw [Nat.cast_mul]; exact hw),Nat.cast_mul]; rfl
  change focus k 1 m U = _
  apply mul_left_cancel₀ (pow_ne_zero (k*m) (MvPolynomial.X_ne_zero (R := K) 0))
  rw [h₀ U hu,← show subst (x K) (shiftY n z) (x K^(k*m)) = x K^(k*m) by simp,
    ← map_mul,h₀ P hp]
  simp only [zoom,pow_one,U,subst_subst,subst_x,shiftY,map_add,map_mul,map_pow,subst_C,subst_y]
  ring_nf

theorem return_layer (hp : Bound (inward k 1) P (-((k:ℤ)*m)))
    (hs : Starts (focus k 1 m P) r) (hn : k*m = 88)
    (hb : 0 < q) (hw : Bound (inward p q) (focus k 1 m P) (-((p:ℤ)*r))) :
    Layer ((p:ℤ)+q*k) q 176 P (q*88-p*(r:ℤ)) (col (front (focus k 1 m P) r p q)) := by
  have hn' : (k:ℤ)*m = 88 := by exact_mod_cast hn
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
  rw [inward_zero,hn',Nat.cast_one] at hm
  rw [inward_zero,hn',Nat.cast_one] at e
  rw [hm] at e
  have h₂ : (q:ℤ)*88-p*r-q*176 = M := by linear_combination -hm
  exact ⟨by rw [h₂]; exact hM,by rw [h₂]; exact e.symm⟩

end J2.Orbit363
