module

public import J2.CommonRow.Square
public import J2.CommonRow.Weierstrass
public import J2.Seven.Shape

/-! # A degree gap for short square and cube tables -/

@[expose] public section
noncomputable section
namespace J2.CommonRow
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q T S U V W : Plane K}
    {a b c d u v t r z J : K} {f g : Polynomial K} {m n e k i j : ℕ}
    {F : ℕ → Plane K → Plane K → Plane K}

theorem zero_of_dvd {b : ℤ} (h : Bound (axis 0) P b) (hi : b < i)
    (hd : x K^i ∣ P) : P = 0 :=
  h.equal_of_dvd (bound_zero _ _) hi (by simpa)

theorem tangent_exact (hp : Bound (axis 0) P (↑(n*2:ℕ)))
    (hq : Bound (axis 0) Q (↑(n*3:ℕ))) (ht : Bound (axis 0) T m)
    (hl : m*3 < n*4) (he : x K^(n*4) ∣ tangent T P Q) :
    tangent T P Q = 0 ∧ Bound (axis 0) T n := by
  have ht₃ : Bound (axis 0) (3*P*T) (↑(n*2:ℕ)+m) :=
    (show Bound (axis 0) (3*P) (↑(n*2:ℕ)) by simpa using hp.nat_mul 3).mul ht
  have hq₂ : Bound (axis 0) (2*Q) (↑(n*3:ℕ)) := by simpa using hq.nat_mul 2
  have hn : tangent T P Q = 0 := by
    apply zero_of_dvd (b := ↑(n*4:ℕ)-1) _ (by omega) he
    exact ((hq₂.mono (by omega)).sub (ht₃.mono (by omega))).add ((ht.pow 3).mono (by omega))
  refine ⟨hn,?_⟩
  by_cases hz : T = 0
  · rw [hz]; exact bound_zero _ _
  obtain ⟨l,hT⟩ := top_exists (axis 0) hz
  have ht' : Bound (axis 0) (T^3) (max (↑(n*2:ℕ)+l) (↑(n*3:ℕ))) := by
    rw [show T^3 = 3*P*T-2*Q by unfold tangent at hn; linear_combination hn]
    have h₃ : Bound (axis 0) (3*P) (↑(n*2:ℕ)) := by simpa using hp.nat_mul 3
    exact ((h₃.mul hT.bound).mono (le_max_left _ _)).sub (hq₂.mono (le_max_right _ _))
  have := (hT.pow 3).le ht'
  exact hT.bound.mono (by omega)

def correction (n : ℕ) (P Q : Plane K) (d v : K) :=
  Q^2-P^3+C d*x K^(n*4)*P+C v*x K^(n*6)

theorem correction_identity (he : tangent T P Q = 0) (hr : P-T^2 = x K^(n*2)*U)
    (d v : K) :
    4*correction n P Q d v = x K^(n*4)*((4*C d-3*U^2)*P)+x K^(n*6)*(4*C v-U^3) := by
  have hh := tangent_identity T P Q
  rw [he,zero_mul,hr] at hh
  unfold correction
  simp only [pow_mul] at hr hh ⊢
  linear_combination -hh - (x K^n)^4*U^2*hr

variable [CharZero K]

theorem cannot_start (h : First P i g) (he : 4*P = x K^j*Q) (hi : i < j) : False := by
  obtain ⟨S,hs,hb⟩ := h.eq
  obtain ⟨R,hr⟩ := (pow_dvd_pow (x K) (show i+1 ≤ j by omega)).trans
    (show x K^j ∣ 4*P from ⟨Q,he⟩)
  rw [hs,mul_left_comm,pow_succ,mul_assoc] at hr
  have hh := congrArg border (mul_left_cancel₀
    (pow_ne_zero i (show x K ≠ 0 from X_ne_zero _)) hr)
  rw [map_mul,map_ofNat,hb,map_mul,border_x,zero_mul] at hh
  exact mul_ne_zero (by norm_num) h.ne hh

theorem no_correction (hp : Bound (axis 0) P (↑(n*2:ℕ))) (hn : border P ≠ 0)
    (hq : Bound (axis 0) Q (↑(n*3:ℕ))) (ht : Bound (axis 0) T m)
    (hl : m*3 < n*4) (he : x K^(n*4) ∣ tangent T P Q)
    (hu : x K^(n*2) ∣ P-T^2) (h : First (correction n P Q d v) i g)
    (hi : n*4 < i) (hi' : i < n*6) : False := by
  obtain ⟨ht',hc⟩ := tangent_exact hp hq ht hl he
  obtain ⟨U,hr⟩ := hu
  have hu : Bound (axis 0) U 0 := by
    have hh := hp.sub ((hc.pow 2).mono (by omega))
    rw [hr] at hh
    exact hh.unpad_x.mono (by omega)
  have hh := correction_identity ht' hr d v
  have he : 4*C d-3*U^2 = 0 := by
    have hb : Bound (axis 0) (4*C d-3*U^2) 0 :=
      (by simpa using (bound_C (axis 0) d).nat_mul 4 : Bound (axis 0) (4*C d) 0).sub
        (by simpa using (hu.pow 2).nat_mul 3)
    apply zero_of_dvd hb (by decide : (0:ℤ) < (↑(1:ℕ):ℤ))
    apply x_pow_cancel_left hn
    obtain ⟨A,ha,_⟩ := h.eq
    have ha' := (pow_dvd_pow (x K) hi).trans
      (show x K^i ∣ 4*correction n P Q d v from dvd_mul_of_dvd_right ⟨A,ha⟩ _)
    rw [hh] at ha'
    have h₁ := dvd_sub ha' (dvd_mul_of_dvd_left
      (pow_dvd_pow (x K) (show n*4+1 ≤ n*6 by omega)) (4*C v-U^3))
    rw [add_sub_cancel_right,pow_succ] at h₁
    rw [pow_one]
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (show x K ≠ 0 from X_ne_zero _))).mp h₁
  rw [he,zero_mul,mul_zero,zero_add] at hh
  exact cannot_start h hh hi'

omit [CharZero K] in
theorem high_difference (h : First (correction n P Q d v) i g) (hi : n*4 ≤ i) :
    x K^(n*2*2) ∣ Q^2-P^3 := by
  rw [show n*2*2 = n*4 by omega]
  obtain ⟨T,ht,_⟩ := h.eq
  have ha := (pow_dvd_pow (x K) hi).trans
    (show x K^i ∣ correction n P Q d v from ⟨T,ht⟩)
  have hb := dvd_sub ha (dvd_mul_of_dvd_right
    (pow_dvd_pow (x K) (show n*4 ≤ n*6 by omega)) (C v))
  rw [correction,add_sub_cancel_right] at hb
  have hc := dvd_sub hb (dvd_mul_of_dvd_left (dvd_mul_left (x K^(n*4)) (C d)) P)
  rwa [add_sub_cancel_right] at hc

/- A squarefree leading polynomial forces the first correction at or before
four times the pole level whenever the square root is short enough. -/
set_option maxHeartbeats 650000 in
theorem Normalized.short [IsAlgClosed K] (h : Normalized 2 3 n i P Q f)
    (hf : f.Monic) (hd : f.natDegree = m) (hs : ∀ w, f.rootMultiplicity w ≤ 1)
    (hp : Bound (axis 0) P (↑(n*2:ℕ))) (hq : Bound (axis 0) Q (↑(n*3:ℕ)))
    (hl : Level (dir 1 1) P (2*m)) (hn : n ≤ m) (hm : m*3 < n*4) (hi : n*4 < i) :
    False := by
  have hn' := h.dp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f
    (by rw [Polynomial.degree_eq_natDegree h.ne,hd]; exact_mod_cast (show m ≠ 0 by omega))
  have hz' : f.rootMultiplicity z = 1 := by
    have hh := (Polynomial.rootMultiplicity_pos h.ne).mpr hz
    have := hs z
    omega
  obtain ⟨F,g,ef,hg⟩ := h.select_simple (by decide) (by decide) (by decide) hz'
  obtain ⟨a,b,c,d,v,he⟩ := ef.weierstrass n P Q
  let A := P+C c*x K^(n*2)
  let B := Q+C a*x K^n*P+C b*x K^(n*3)
  rw [he] at hg
  change First (correction n A B d v) i g at hg
  have ha : border A = f^2 := by simp [A,h.left,hn'.ne']
  have hb : border B = f^3 := by simp [B,h.right,hn'.ne']
  have ax : Bound (axis 0) (x K) 1 := bound_x _ _
  have hA : Bound (axis 0) A (↑(n*2:ℕ)) :=
    hp.add (((ax.pow _).C_mul _).mono (by omega))
  have hB : Bound (axis 0) B (↑(n*3:ℕ)) :=
    (hq.add ((((ax.pow n).C_mul _).mul hp).mono (by omega))).add
      (((ax.pow _).C_mul _).mono (by omega))
  have hL : Level (dir 1 1) A (2*m) :=
    hl.add ((((bound_x K _).pow _).C_mul _).mono (by rw [dir_zero,dir_one]; omega))
  obtain ⟨T,_,hT,_,hu,ht⟩ := lift_square hf hd (by omega) hs ha hb
    (by decide : 0 < (1:ℕ)) hL (high_difference hg hi.le)
  have ht' : Bound (axis 0) T m := by
    intro t ht
    have := hT t ht
    rw [wt_dir,dir_one] at this
    rw [wt_axis]
    omega
  rw [show n*2*2 = n*4 by omega] at ht
  exact no_correction hA (by rw [ha]; exact pow_ne_zero _ h.ne) hB ht' hm ht hu hg hi
    (by have := h.lt; omega)

end J2.CommonRow
