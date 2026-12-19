module

public import J2.ThreeEightyFour.TwelveLift
import J2.Local.Corrections

/-! # The first odd row of the lifted bracket -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

variable {F : ℕ → Plane K → Plane K → Plane K}

omit [CharZero K] [IsAlgClosed K] in
theorem expansion_odd (e : Expansion 2 3 F) (h : OddGap P n) (g : OddGap Q n)
    (hn : n%2 = 1) :
    coeffX (F 4 P Q) n = 2*border Q*coeffX Q n - 3*border P^2*coeffX P n := by
  induction e with
  | base =>
    simp only [coeffX_sub,g.power hn,h.power hn]
    norm_num
  | @sub G u v k _ hk _ α ih =>
    dsimp only
    rw [coeffX_sub,ih,coeffX_scale]
    have hz : coeffX (x K^(k*4)*(P^u*Q^v)) n = 0 := by
      rcases lt_or_ge n (k*4) with hl|hl
      · exact coeffX_vanish (dvd_mul_right _ _) hl
      rw [show n = k*4+(n-k*4) by omega,coeffX_pad]
      exact ((h.pow u).mul (g.pow v)) _ (by omega) (by omega)
    rw [hz,mul_zero,sub_zero]

omit [IsAlgClosed K] [CharZero K] in
theorem shifted_zero (hp : OddGap P n) (h : i ≤ n) (hi : i%2 = 1)
    (hj : j%2 = 0) (hj' : 0 < j) : coeffX (x K^j*P) i = 0 := by
  rcases lt_or_ge i j with hl|hl
  · exact coeffX_vanish (dvd_mul_right _ _) hl
  rw [show i = j+(i-j) by omega,coeffX_pad]
  exact hp _ (by omega) (by omega)

omit [IsAlgClosed K] [CharZero K] in
private theorem expansion_source (e : Expansion 2 3 F)
    (hp : OddGap P n) (hq : OddGap Q n) (hj : localJac 8 12 P Q = MvPolynomial.C J*x K^14) :
    ∃ R, localJac 8 24 P (F 4 P Q) = x K^14*R ∧
      border R = 2*C J*border Q ∧
      ∀ i, i ≤ n → i%2 = 1 → coeffX R i = 2*C J*coeffX Q i := by
  induction e with
  | base =>
    refine ⟨MvPolynomial.C J*Q + MvPolynomial.C J*Q,?_,?_,?_⟩
    · have he : localJac 8 8 P P = 0 := by unfold localJac;ring
      rw [localJac_sub,show (24:ℤ) = ↑(2:ℕ)*12 by decide,localJac_pow,hj,
        show (↑(2:ℕ)*12:ℤ) = ↑(3:ℕ)*8 by decide,localJac_pow,he]
      norm_num
      ring
    · rw [map_add,map_mul,border_C]; ring
    · intros; rw [coeffX_add,coeffX_scale]; ring
  | @sub F u v k _ hk he c ih =>
    obtain ⟨R,hr,hb,hh⟩ := ih
    have hc := localJac_correction (i := u) (j := v) (E := 8) (F := 12)
      (B := u*8+v*12) rfl (T := 24) (by omega) P Q c
    rw [show ((24:ℤ)-(u*8+v*12)).toNat = k*4 by omega,hj] at hc
    refine ⟨R-MvPolynomial.C (c*v*J)*(x K^(k*4)*(P^u*Q^(v-1))),?_,?_,?_⟩
    · dsimp only
      rw [localJac_sub,hr,hc,map_mul,map_mul,map_natCast]
      ring
    · simp only [map_sub,hb,map_mul,map_pow,border_x,zero_pow (by omega : k*4 ≠ 0),
        zero_mul,mul_zero,sub_zero]
    · intro i hi hi'
      rw [coeffX_sub,hh _ hi hi',coeffX_scale,
        shifted_zero ((hp.pow _).mul (hq.pow _)) hi hi' (by omega) (by omega),mul_zero,sub_zero]

omit [IsAlgClosed K] in
theorem propagate (hf : f ≠ 0) (hz : f.rootMultiplicity z = 3) (hl : f.natDegree = 12)
    (hp : border P = f^2) (ho : OddGap P n) (hj : OddGap (localJac 8 10 P H) n) :
    OddGap H n := by
  intro i hi hi'
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hh : OddGap H i := fun j hj hj' => ih j hj (by omega) hj'
    have he := hj i hi hi'
    rw [(ho.before hi.le).jac hh hi',ho i hi hi',hp,map_zero] at he
    have hr : RowRel 8 (10-(i:ℤ)) (f^2) (coeffX H i) := by
      unfold RowRel
      norm_num at he ⊢
      linear_combination he
    by_contra hn
    have ht := hr.orders (by decide) (pow_ne_zero _ hf) hn (by rw [natDegree_pow,hl];decide) z
    rw [order_pow hf,hz] at ht
    omega

omit [IsAlgClosed K] [CharZero K] in
theorem tangent (hp : border P = f^2) (hq : border Q = f^3) (hf : f ≠ 0)
    (e : Expansion 2 3 F) (he : F 4 P Q = x K^14*H)
    (h : OddGap P n) (g : OddGap Q n) (hn : n%2 = 1) (hl : n < 14) :
    2*coeffX Q n = 3*f*coeffX P n := by
  have hv := expansion_odd e h g hn
  rw [he,coeffX_vanish (dvd_mul_right _ _) hl,hp,hq] at hv
  apply mul_left_cancel₀ (pow_ne_zero 3 hf)
  linear_combination -hv

omit [IsAlgClosed K] in
theorem start (h : Column P Q f J) (e : Expansion 2 3 F) (he : F 4 P Q = x K^14*H)
    (hp : OddGap P n) (hq : OddGap Q n) (hn : n%2 = 1) :
    OddGap H n ∧
    8*f^2*derivative (border H) - 10*border H*derivative (f^2) = 2*C J*f^3 ∧
    coeffX (localJac 8 10 P H) n = 2*C J*coeffX Q n := by
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (group f 3).card from
    lt_of_lt_of_le (by decide) h.count.1)
  obtain ⟨R,hr,hb,hh⟩ := expansion_source e hp hq h.equation
  rw [he,show localJac 8 24 P (x K^14*H) =
    x K^14*localJac 8 10 P H from localJac_pad (by decide : (10:ℤ) ≤ 24) 8 P H] at hr
  have hv := mul_left_cancel₀ (pow_ne_zero 14 (show x K ≠ 0 from MvPolynomial.X_ne_zero _)) hr
  subst R
  refine ⟨propagate h.monic.ne_zero ((mem_group (by decide : 0 < 3)).mp hz) h.degree
    h.first hp ?_,?_,hh _ le_rfl hn⟩
  · intro i hi hi'
    rw [hh i hi.le hi',hq i hi hi',mul_zero]
  rw [border_localJac,h.first,h.second] at hb
  norm_num at hb
  linear_combination hb

variable {A B D R S Y : K[X]}

def swing (f B D Y : K[X]) := 8*f^2*Y-10*B*D

omit [IsAlgClosed K] [CharZero K] in
private theorem swing_degree (hf : f.natDegree = 12) (hb : B.natDegree = 30)
    (hd : D.natDegree ≤ 24+n) (h₀ : (B^2-C a*f^5).natDegree ≤ 44)
    (h₁ : (2*B*Y-C a*(f^2*R+D*f^3)).natDegree ≤ 44+n) (hr : 2*R = 3*f*D) :
    (swing f B D Y).natDegree ≤ 38+n := by
  by_cases hz : swing f B D Y = 0
  · simp [hz]
  have hh : B*swing f B D Y = 4*f^2*(2*B*Y-C a*(f^2*R+D*f^3))-10*(B^2-C a*f^5)*D := by
    unfold swing
    linear_combination 2*C a*f^4*hr
  have ht : (B*swing f B D Y).natDegree ≤ 68+n := by
    rw [hh]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · have ht : (4*f^2).natDegree ≤ 24 := natDegree_mul_le.trans (by simp [hf,natDegree_pow])
      exact natDegree_mul_le.trans (by omega)
    have ht : (10*(B^2-C a*f^5)).natDegree ≤ 44 := natDegree_mul_le.trans (by simpa using h₀)
    exact natDegree_mul_le.trans (by omega)
  rw [natDegree_mul (by rintro rfl; simp at hb) hz,hb] at ht
  omega

omit [IsAlgClosed K] in
theorem variation (h : Column P Q f J) (l : Lift P Q)
    (hp : OddGap P n) (hq : OddGap Q n) (hn : n%2 = 1) (hl : n < 14)
    (hd : (coeffX P n).natDegree ≤ 24+n) :
    2*coeffX Q n = 3*f*coeffX P n ∧
    ∃ S : K[X], S.natDegree ≤ 38+n ∧
      (6-n:K[X])*C J*f^2*coeffX P n =
        (18-n:K[X])*derivative f*S-4*f*derivative S := by
  obtain ⟨F,H,a,b,e,he,hB,hh⟩ := l.witness
  have ht := tangent h.first h.second h.monic.ne_zero e he hp hq hn hl
  obtain ⟨ho,h₀,h₁⟩ := start h e he hp hq hn
  refine ⟨ht,swing f (border H) (coeffX P n) (coeffX H n),?_,?_⟩
  · have hv := hh 0
    rw [coeffX_zero,map_sub,map_sub,map_pow,map_mul,border_C,map_mul,h.first,h.second,
      map_mul,border_C,map_mul,map_pow,border_x,zero_pow (by decide),zero_mul,mul_zero,
      sub_zero,← pow_add] at hv
    have hw := hh n
    rw [coeffX_sub,coeffX_sub,ho.power hn,coeffX_scale,hp.project hq hn,h.first,h.second,
      coeffX_scale,shifted_zero (hp.mul ho) le_rfl hn (by decide) (by decide),mul_zero,
      sub_zero] at hw
    norm_num at hw hv
    exact swing_degree h.degree hB hd hv hw ht
  rw [hp.jac ho hn,h.first] at h₁
  unfold swing
  simp only [derivative_sub,derivative_mul,derivative_pow,derivative_ofNat] at h₀ h₁ ⊢
  norm_num [map_ofNat] at h₀ h₁ ⊢
  apply mul_left_cancel₀ (mul_ne_zero (show (2:K[X]) ≠ 0 by norm_num) h.monic.ne_zero)
  linear_combination 8*f^2*h₁ - (18-n:K[X])*coeffX P n*h₀ + 8*f^2*C J*ht

end J2.ThreeEightyFour.Twelve
