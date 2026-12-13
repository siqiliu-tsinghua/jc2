module

public import J2.FourFive.Column
public import J2.Twisted.Center

/-! # Projective turn and the two probes of the quartic column -/

@[expose] public section
noncomputable section
namespace J2.FourFive
open Light MvPolynomial Residue
variable {K : Type*} [Field K] {P Q : Plane K} {n : ℕ} {f : Polynomial K}
  {v : Probe K} {D : Duo K} {J z : K}

theorem turn_upper (hp : Bound ordinary P (6*n)) (hl : Bound (inward 7 5) P (-(7*(4*n)))) :
    Bound (dir 2 7) (turn (6*n) P) (14*n) := by
  intro d hd
  obtain ⟨u,hu,rfl⟩ := turn_hit hd
  have ht := hl u hu
  have he := hp u hu
  rw [wt_inward] at ht
  rw [wt_dir,idx_left,idx_right,Int.toNat_of_nonneg (sub_nonneg.mpr he),wt_ordinary,
    degree_pair,Nat.cast_add]
  omega

theorem monic (hp : Bound (dir 2 7) P (14*n)) (hn : (border P).coeff (2*n) ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ MonicY (C a*P) (2*n) := by
  let c := (border P).coeff (2*n)
  refine ⟨c⁻¹,inv_ne_zero hn,⟨?_,?_⟩⟩
  · apply Bound.C_mul
    intro d hd
    have := hp _ hd
    rw [wt_dir] at this
    rw [wt_axis]; omega
  · rw [slice_scale,Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero (slice_bound hp (by omega))),Polynomial.coeff_zero_eq_eval_zero,
      slice_border,← map_mul,inv_mul_cancel₀ hn,map_one]

theorem reverse_coeff (hp : Bound ordinary P ↑(n*6:ℕ)) (hf : f ≠ 0)
    (hd : f.natDegree = 6) (h₀ : f.rootMultiplicity 0 = 4)
    (hb : border P = f^n) :
    (border (turn ↑(n*6:ℕ) P)).coeff (2*n) ≠ 0 := by
  have hh : (border P).natDegree = n*6 := by rw [hb,Polynomial.natDegree_pow,hd]
  have ht : f.reverse.natDegree = 2 := by
    rw [row_order_zero] at h₀
    rw [Polynomial.reverse_natDegree,hd,h₀]
  have h₁ : (f.reverse^n).natDegree = 2*n := by rw [Polynomial.natDegree_pow,ht,mul_comm]
  rw [hp.turn_border_eq,← hh,← Polynomial.reverse,hb,reverse_pow,← h₁,Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr (pow_ne_zero _ (mt Polynomial.reverse_eq_zero.mp hf))

def duoMove (D : Duo K) (G : Polynomial K) : Duo K :=
  ⟨D.v.moved G,D.w.moved G,by rw [Probe.moved_z,Probe.moved_z]; exact mt add_right_cancel D.ne⟩

theorem move (h : Good D n P) (G : Polynomial K) (hg : G.natDegree ≤ 3) :
    Good (duoMove D G) n (Twisted.moveBy G P) := by
  refine ⟨h.upper.subst (bound_x _ _) ((bound_y _ _).sub ((along_upper G).mono
    (by rw [dir_one];omega))),?_⟩
  simp only [Duo.Both,duoMove,Twisted.moveBy,Probe.moved_app]
  exact h.both

variable [CharZero K] [IsAlgClosed K]

theorem Column.probe (h : Column P Q f J) (hz : z ≠ 0) (ht : f.rootMultiplicity z = 1) :
    ∃ v : Probe K, v.z = z⁻¹ ∧ Deep 6 24 (v.app (turn 24 P)) ∧
      Deep 6 30 (v.app (turn 30 Q)) := by
  have hs : Starts (center z P) 4 := row_center_starts
    (h.first.trans_ne (pow_ne_zero _ h.monic.ne_zero)) (by
      rw [h.first,order_pow h.monic.ne_zero,ht])
  exact probes (a := 6) (E := 24) (F := 30) (c := 5) h.left h.right hs hz (by decide)
    rfl (by decide) h.eqn h.jn (by decide +kernel)

theorem Column.pair (h : Column P Q f J) :
    ∃ (D : Duo K) (U V : Plane K) (j : K), j ≠ 0 ∧
      Good D 4 U ∧ Good D 5 V ∧ MonicY U 8 ∧ MonicY V 10 ∧
      Bound ordinary U 24 ∧ Bound ordinary V 30 ∧
      localJac 24 30 U V = C j*(x K^49*y K^3) := by
  obtain ⟨t,w,ht,hw,htw,h₁,h₂⟩ := h.lights
  obtain ⟨v₁,hv₁,hp₁,hq₁⟩ := h.probe ht h₁
  obtain ⟨v₂,hv₂,hp₂,hq₂⟩ := h.probe hw h₂
  let D : Duo K := ⟨v₁,v₂,by rw [hv₁,hv₂]; exact inv_injective.ne htw⟩
  have hu := turn_upper (n := 4) h.left h.tie.first
  have hv := turn_upper (n := 5) h.right h.tie.second
  obtain ⟨a,ha,hm⟩ := FourFive.monic hu (reverse_coeff (n := 4) h.left h.monic.ne_zero h.degree h.heavy h.first)
  obtain ⟨b,hb,hk⟩ := FourFive.monic hv (reverse_coeff (n := 5) h.right h.monic.ne_zero h.degree h.heavy h.second)
  have hp : D.Both 6 24 (turn 24 P) := ⟨hp₁,hp₂⟩
  have hq : D.Both 6 30 (turn 30 Q) := ⟨hq₁,hq₂⟩
  refine ⟨D,C a*turn 24 P,C b*turn 30 Q,a*b*(-J),mul_ne_zero (mul_ne_zero ha hb)
    (neg_ne_zero.mpr h.jn),⟨hu.C_mul a,hp.dvd (dvd_mul_left _ _)⟩,
    ⟨hv.C_mul b,hq.dvd (dvd_mul_left _ _)⟩,hm,hk,h.left.turn_bound.C_mul a,
    h.right.turn_bound.C_mul b,?_⟩
  rw [localJac_scale,turn_source_pow (m := 3) h.left h.right h.eqn (by decide),
    ← mul_assoc,← map_mul]

structure System (F : Form K) (G : Polynomial K) (j : K) : Prop where
  jn : j ≠ 0
  degree : G.natDegree ≤ 3
  original : G = 0 → Bound ordinary F.first 24 ∧ Bound ordinary F.second 30
  equation : localJac 24 30 F.first F.second = C j*(x K^49*moveY G^3)

theorem Column.system (h : Column P Q f J) :
    ∃ (F : Form K) (G : Polynomial K) (j : K), System F G j := by
  obtain ⟨D,U,V,j,jn,hu,hv,hm,hk,hd,hd',he⟩ := h.pair
  obtain ⟨G,hg,hh⟩ := Twisted.center_of_monic (n := 7) hm
  have hl := hg.trans (slice_bound (m := 3) hu.upper (by decide))
  obtain ⟨F,h₁,h₂⟩ := form (move hu G hl) (move hv G hl)
    (Twisted.monic_move hm _) (Twisted.monic_move hk _) hh
  refine ⟨F,G,j,jn,hl,?_,?_⟩
  · intro hz
    rw [← h₁,← h₂,hz]
    simpa [Twisted.moveBy,moveY] using And.intro hd hd'
  · rw [← h₁,← h₂]
    exact moveY_source he G

end J2.FourFive
