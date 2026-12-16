module

public import J2.FourClusters.Rows

/-! # The fourth and eighth terminal rows are two infinitesimal dilations -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


/-- Remove the contribution of the fourth row from the eighth. Both
variations then have the same affine determinant bound. -/
theorem transport (a b : K) (f g : K[X]) :
    let L := act (3*a) b f
    let M := act (4*a) b g
    act (12*a) b (3*g^2*M-4*f^3*L) =
      3*g^2*act (4*a) b M-4*f^3*act (3*a) b L+6*g*M^2-12*f^2*L^2 := by
  dsimp only
  generalize hL : act (3*a) b f = L
  generalize hM : act (4*a) b g = M
  simp only [act,GD.radial,map_mul,map_ofNat,derivative_sub,derivative_mul,derivative_pow,
    derivative_ofNat,map_natCast,zero_mul,zero_add] at *
  push_cast at *
  rw [← hL,← hM]
  norm_num
  ring

def fourth (P : Plane K) (a b : K) := coeffX P 4-act a b (border P)

def eighth (P : Plane K) (a b c d : K) :=
  2*coeffX P 8-act a b (coeffX P 4)-act c d (border P)

structure Motion (P : Plane K) (a b c d : K) : Prop where
  quiet : Quiet P 6
  first : fourth P a b = 0
  second : eighth P a b c d = 0

variable {d : K}

theorem doubled [CharZero K] (h : Corner A B u J) (ha : Quiet A 6) (hb : Quiet B 6)
    (h₁ : coeffX A 4 = act (3*a) b (border A))
    (h₂ : coeffX B 4 = act (4*a) b (border B)) :
    ∃ c d, Motion A (3*a) b (3*c) d ∧ Motion B (4*a) b (4*c) d := by
  let L := 2*coeffX A 8-act (3*a) b (coeffX A 4)
  let M := 2*coeffX B 8-act (4*a) b (coeffX B 4)
  have he : 3*(border B)^2*M-4*(border A)^3*L =
      2*coeffX (B^3-A^4) 8-act (12*a) b (coeffX (B^3-A^4) 4) := by
    have hp : Quiet A 4 := fun j hj ht => ha j hj (by omega)
    have hq : Quiet B 4 := fun j hj ht => hb j hj (by omega)
    unfold L M
    rw [ha.quadratic hb,hp.linear hq (by decide) (by decide),h₁,h₂,transport]
    ring
  have hl : L.natDegree ≤ 9 := by
    unfold L
    rw [← map_ofNat (C : K →+* K[X]) 2]
    exact (natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (h.first.degree (by decide))) ((act_le ..).trans (h.first.degree (by decide))))
  have h₈ : L.coeff 8 = 0 := by
    have hz (i : ℕ) (hi : 4 ∣ i) : (coeffX A i).coeff 8 = 0 := by
      rw [coeffX_coeff]
      by_contra hn
      have := h.first _ _ hn
      omega
    unfold L
    rw [coeff_sub,coeff_ofNat_mul,act_coeff,
      hz 8 (by decide),hz 4 (by decide),mul_zero,mul_zero,sub_zero]
  have hd : (3*(border B)^2*M-4*(border A)^3*L).natDegree ≤ 16 := by
    rw [he,← map_ofNat (C : K →+* K[X]) 2]
    exact (natDegree_sub_le ..).trans (max_le
      ((natDegree_C_mul_le ..).trans (h.low₈ ha hb))
      ((act_le ..).trans (h.low (by decide))))
  obtain ⟨c,d,hu,hv⟩ := tangent h.form h.un h.jn h.low₀ hl h₈ hd
  exact ⟨_,_,⟨ha,sub_eq_zero.mpr h₁,sub_eq_zero.mpr hu⟩,hb,
    sub_eq_zero.mpr h₂,sub_eq_zero.mpr hv⟩

theorem Corner.motion [CharZero K] (h : Corner A B u J) :
    ∃ a b c d : K, Motion A (3*a) b (3*c) d ∧ Motion B (4*a) b (4*c) d := by
  obtain ⟨ha,hb⟩ := h.quiet
  obtain ⟨a,b,h₁,h₂⟩ := h.tangent_at (i := 4) (by decide) (by decide)
    (fun j hj ht => ha j hj (by omega)) (fun j hj ht => hb j hj (by omega))
  exact ⟨a,b,doubled h ha hb h₁ h₂⟩

end J2.FourClusters
