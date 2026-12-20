module

public import J2.CommonRow.InnerBox
public import J2.RatioMoment.Ramified
public import J2.Residue.LevelZero
import J2.Residue.Select
import J2.Residue.Passage

/-! # Transporting vanishing moments through a ramified inward change of variables -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q U V H Z : Plane K} {z J α β : K} {f : K[X]}
    {m n r s w v a d e k b B D g u l c M i q : ℕ}

variable [CharZero K] [IsAlgClosed K] {j N : ℕ}

/-- The outer level gives zero and all other roots are too small to
contribute.  Read the selected term in the ramified inner variables. -/
theorem Joined.moment (h : Joined r s D c b a v B P Q U V f)
    (ho : ∀ t : K, t ≠ 0 → f.rootMultiplicity t ≤ l)
    (hc : c*l ≤ D) (hpow : (r*D+k-s*D)*l < D)
    (hi : (j+s*b)*a < k+(r*b-1)*a) (hk : v*i+a*(j+s*B) = 1*k+a*(r*B-1))
    (hn : k+2*(r*D) < N) (hm : a*(r*B)+(a*(j+s*B)+v*M) ≤ 1*N) :
    AtIndex (ramify v U) (ramify v (y K^j*V)) (r*B) (v*M) (v*i) 0 := by
  obtain ⟨J,g⟩ := h.outer
  have hr := Nat.zero_lt_of_lt g.left
  have hl := Nat.mul_pos hr h.bp
  have hh := Nat.mul_lt_mul_of_pos_left h.less hr
  have hb : Level (dir 1 a) (y K^j*Q) (j+s*b) :=
    (((bound_y _ _).pow _).mul h.right).mono (by rw [Nat.cast_add,add_mul])
  have hd : (border P).natDegree = r*b := by rw [g.first,natDegree_pow,g.degree]
  have hne : border P ≠ 0 := by rw [g.first]; exact pow_ne_zero _ g.monic.ne_zero
  obtain ⟨T,R,hw,he⟩ := above_level h.left hb hne hd (hl.trans hh) h.ap (N := N) hi
  have ht (x : K) : (border T).rootMultiplicity x = r*f.rootMultiplicity x := by
    rw [hw.full_order (by omega) hne hd,g.first,order_pow g.monic.ne_zero]
  have hs : Source P Q (r*D) (s*D) c := by
    refine ⟨J,?_⟩
    rw [g.equation,add_mul]
    congr 2
    omega
  have hw' := hw.select_power (z := 0) (by rw [ht,h.zero]) hl hh hn (hs.multiple (y K^j)) (by
    intro t hne _
    rw [ht]
    have h₀ := ho t hne
    constructor
    · norm_cast
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left r ((Nat.mul_le_mul_left c h₀).trans hc)
    · have h₁ : (↑(r*D:ℕ):ℤ)+k-↑(s*D:ℕ) ≤ ↑(r*D+k-s*D:ℕ) := by omega
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h₁ (Int.natCast_nonneg _)) ?_
      exact_mod_cast (show (r*D+k-s*D)*(r*f.rootMultiplicity t) < r*D by
        rw [mul_left_comm]
        exact Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ h₀).trans_lt hpow) hr))
  have hv : Value P (y K^j*Q) (r*B) N k 0 := by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply,he] using hw'
  obtain ⟨α,hα,hp⟩ := h.first.link
  obtain ⟨β,hβ,hq⟩ := h.second.link
  have hrm : RatioMoment.Ramified a 1 (r*B) (s*B) P Q (ramify v U) (ramify v V) :=
    ⟨h.ap,by decide,hl,h.first.width,h.second.width,α,β,hα,hβ,hp.symm,hq.symm⟩
  obtain ⟨_,_,h₁⟩ := hrm.descend hv hk hm
  rw [mul_zero] at h₁
  simpa only [map_mul,map_pow,ramify_y] using h₁

end J2.CommonRow
