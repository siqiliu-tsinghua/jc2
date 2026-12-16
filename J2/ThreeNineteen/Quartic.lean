module

public import J2.TwoThirtyOne.Single
public import J2.Path.Apply

/-! # The quartic angle for s = 4r − 1 with a single horizontal point -/

@[expose] public section
noncomputable section
namespace J2.ThreeNineteen
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}
variable {r s a : ℕ}

set_option maxHeartbeats 650000 in
/-- On this ray the quadratic moment of Q/P³ first reads the linear
    compressed residue, independently of the size of r. -/
theorem quartic {R : Plane K} {f : K[X]} {J : K}
    (h : Data r s 3 2 6 4 P Q R f J) (hz : f.rootMultiplicity 0 = 4)
    (hl : ∀ z : K, z ≠ 0 → f.rootMultiplicity z ≤ 1)
    (hsr : s+1 = 4*r) (ha : a+1 = 3*r) (hab : a.Coprime s)
    (hchild : Sieve.children r s 3 2 4 (Sieve.survives r s 4) = false) : False := by
  have hr := h.left
  have hs : 0 < s := by omega
  obtain ⟨_,_,_,g⟩ := h.diagonal_data (by decide) (by decide) (by decide) (by decide)
    (z := 0) (by omega) (by omega)
  obtain ⟨_,_,_,α,u,hα⟩ := g.double_side (by decide) (by decide) rfl (z := 0) (by omega) (by omega)
  obtain ⟨S,ht⟩ := u.table.power_table (by decide : 0 < 3) (by omega) (by decide)
    (quad_level α)
  have he := u.table.double_moment u.source (by decide) (by omega) (by omega) (by omega)
    (by omega) hα (by decide) (q := a-2) (by omega) ht
  rw [Nat.sub_add_cancel (by omega : 2 ≤ a)] at he
  let N := a+2*(3*(r*3))+1+(a*(3*(r*4))+(a*(2+s*4)+1))
  have hw : ((↑(3*(r*3):ℕ):ℤ)+a-↑(s*3:ℕ))*↑(3*r:ℕ) < ↑(3*(r*3):ℕ) := by
    rw [show (↑(3*(r*3):ℕ):ℤ)+a-↑(s*3:ℕ) = 2 by omega]
    omega
  have hv := u.single_moment ht (by decide) hz (by decide) (by decide) hl
    (by omega) (N := N) (by unfold N; omega) hw he
  have hc := u.at_zero hz (by decide)
  have h₁ : (r+s)*3-2 = 5*a := by omega
  have h₂ : (r+s)*4-1 = 5*s := by omega
  obtain ⟨_,_,path,_,t⟩ := hc.forced hchild hab (by rw [h₁,h₂]; ring)
  obtain ⟨rfl,rfl⟩ := path.trivial hc (by decide)
  have hp := hc.first.column_degree t.ap t.bp t.first
  have hq := hc.second.column_degree t.ap t.bp t.second
  have hj := t.end_eqn u.equation (d := 1) (by omega) (by decide)
    (by rw [h₁,show r*4+s*4 = s*5+1 by omega]; ring)
  obtain ⟨T,hd,htop,hdiv⟩ := hv.weighted_power_leading (by omega) t.ap t.bp t.first t.second
    (MomentLead.quad (by omega)) (by
      rw [mul_comm s a,← mul_add,show s+(3*(r*4)-1) = 2+s*4 by omega])
    (le_trans (by unfold N; omega : _ ≤ N) (Nat.le_mul_of_pos_left N hs)) hp
  exact GD.linear_residue (q := 5) (d := 1) (w := 2) (p := 1) (j := 3) (e := r-1)
    hp hq (fun _ => t.first.initial_gap t.coprime) (fun _ => t.second.initial_gap t.coprime)
    hj (by simp [u.jn,hs.ne']) (by omega) hs (by decide) hs
    (by omega) (by omega) (by omega) (by decide) (by decide) (by decide) (by omega)
    (fun hd => by have := Nat.le_of_dvd (by omega : 0 < r-1) hd; omega) (by omega) hd
    (by simpa only [initialCol,pow_one] using hdiv) (htop.trans (zero_mul _))

theorem quartic_branch (h : Branch P Q H z 21 r s 15 6 3 1 3 2 4)
    (hsr : s+1 = 4*r) (ha : a+1 = 3*r) (hab : a.Coprime s)
    (hchild : Sieve.children r s 3 2 4 (Sieve.survives r s 4) = false)
    (hc : ((Sieve.Edge.mk 15 6 3 1 3 2 4).corners r s).all (fun t =>
      decide (t.2.sum < 4+4) && t.2.all fun i => decide (i ≤ 1 ∨ i = 4)) = true) :
    False := by
  obtain ⟨hz,hl⟩ := h.single_orbit (by decide) hc
  obtain ⟨_,_,_,_,g,_,_⟩ := Cover.full h (γ := 4) rfl rfl
  refine quartic (g.translate (z^3)) ?_ ?_ hsr ha hab hchild
  · rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C,zero_add,hz]
  intro t ht
  rw [order_comp g.monic.ne_zero (by rw [derivative_add,derivative_C]; simp),eval_add,eval_X,eval_C]
  exact hl _ (by simpa using ht)

theorem second (g : Routed P Q H z 4 15 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩) : False := by
  exact quartic_branch g.toBranch (a := 11) rfl rfl (by decide)
    (by decide +kernel) (by decide +kernel)

theorem at399 (g : Routed P Q H z 5 19 15 6 15 6 3 1 3 2 4 ⟨15,3,[]⟩) : False := by
  exact quartic_branch g.toBranch (a := 14) rfl rfl (by decide)
    (by decide +kernel) (by decide +kernel)

end J2.ThreeNineteen
