module

public import J2.Double.Approx

/-! # Removing the three possible resonant rows -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Double

variable {K : Type*} [Field K] {P S V T : Plane K} {d m n k : ℕ} {b : ℤ}

theorem resonance (hm : 0 < m) (hc : Nat.Coprime m d) (hn : n < 3*m)
    (he : 3*(d:ℤ)*(↑(2*m : ℕ):ℤ)-2*d*n = (↑(2*m : ℕ):ℤ)*k) :
    n = 0 ∧ k = 3*d ∨ n = m ∧ k = 2*d ∨ n = 2*m ∧ k = d := by
  have hh : d*n+m*k = m*(3*d) := by
    apply Nat.cast_injective (R := ℤ)
    push_cast at he ⊢
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination -he
  have hd : m ∣ d*n := (Nat.dvd_add_iff_left (dvd_mul_right m k)).mpr ⟨_,hh⟩
  obtain ⟨a,rfl⟩ := hc.dvd_of_dvd_mul_left hd
  have ha : a < 3 := by rw [mul_comm 3] at hn; exact Nat.lt_of_mul_lt_mul_left hn
  have hk : d*a+k = 3*d := by
    apply Nat.mul_left_cancel hm
    rw [mul_add,← mul_assoc,mul_comm m d,mul_assoc,hh]
  interval_cases a <;> simp_all <;> omega

theorem pad_top (h : MonicY P n) (c : K) (k : ℕ) :
    Bound (axis 1) (C c*(x K^k*P)) n ∧
    slice (C c*(x K^k*P)) n = Polynomial.C c*Polynomial.X^k := by
  have hb : Bound (axis 1) (x K^k) (↑(0:ℕ):ℤ) :=
    ((bound_x _ _).pow k).mono (by simp [axis])
  refine ⟨((hb.mul h.bound).C_mul _).mono (by omega),?_⟩
  have he := hb.slice_mul h.bound
  rw [zero_add,h.top,slice_x_pow,ite_eq_left rfl,mul_one] at he
  rw [slice_scale,he]

theorem pad_self (P : Plane K) (c : K) (d : ℕ) :
    localJac (2*d) (3*d) P (C c*(x K^d*P)) = 0 := by
  have he := localJac_pad (F := 2*d) (T := 3*d) (by omega) (2*d) P P
  rw [show (3*(d:ℤ)-2*d).toNat = d by omega] at he
  rw [localJac_C_mul,he,show localJac (2*d) (2*d) P P = 0 by unfold localJac; ring,
    mul_zero,mul_zero]

theorem pad_unit (P : Plane K) (c : K) (d : ℕ) :
    localJac (2*d) (3*d) P (C c*(x K^(3*d)*1)) = 0 := by
  have he := localJac_pad (F := 0) (T := 3*d) (by omega) (2*d) P 1
  rw [show (3*(d:ℤ)-0).toNat = 3*d by omega] at he
  rw [localJac_C_mul,he,show localJac (2*d) 0 P 1 = 0 by simp [localJac,radial],
    mul_zero,mul_zero]

theorem pad_root (P S : Plane K) (c : K) (d : ℕ) :
    localJac (2*d) (3*d) P (C c*(x K^(2*d)*S)) =
      C c*(x K^(2*d)*localJac (2*d) d P S) := by
  have he := localJac_pad (F := d) (T := 3*d) (by omega) (2*d) P S
  rw [show (3*(d:ℤ)-d).toNat = 2*d by omega] at he
  rw [localJac_C_mul,he]

variable [CharZero K]

theorem peel (hm : 0 < m) (hc : Nat.Coprime m d)
    (hp : MonicY P (2*m)) (hs : MonicY S m)
    (hv : Top (axis 1) V (n:ℤ)) (hn : n < 3*m)
    (hj : Bound (axis 1) (localJac (2*d) (3*d) P V) (2*(m:ℤ)-2)) :
    ∃ W : Plane K, ∃ c : K, Bound (axis 1) (V-W) ((n:ℤ)-1) ∧
      localJac (2*d) (3*d) P W = C c*(x K^(2*d)*localJac (2*d) d P S) := by
  have he := hp.euler hv.bound hj (by omega)
  have hv' : slice V n ≠ 0 := row_ne (homogeneous_face _ _ _) hv.ne
  have hn' := euler_kernel he hv'
  have ht := euler_single he (by omega) hn'
  let c := (slice V n).coeff (slice V n).natDegree
  have hd {U : Plane K} (h : MonicY U n) (k : ℕ) (hk : (slice V n).natDegree = k) :
      Bound (axis 1) (V-C c*(x K^k*U)) ((n:ℤ)-1) := by
    obtain ⟨hb,hq⟩ := pad_top h c k
    apply (hv.bound.sub hb).drop_slice
    rw [slice_sub,hq,← hk,sub_eq_zero]
    exact ht
  rcases resonance hm hc hn hn' with ⟨rfl,hk⟩|⟨rfl,hk⟩|⟨rfl,hk⟩
  · have hu : MonicY (1:Plane K) 0 :=
      ⟨by simpa using bound_y_pow K 0,by simpa using slice_y_pow (K := K) 0 0⟩
    exact ⟨_,0,hd hu _ hk,by rw [pad_unit,map_zero,zero_mul]⟩
  · exact ⟨_,c,hd hs _ hk,pad_root _ _ _ _⟩
  · exact ⟨_,0,hd hp _ hk,by rw [pad_self,map_zero,zero_mul]⟩

theorem trim (hm : 0 < m) (hc : Nat.Coprime m d)
    (hp : MonicY P (2*m)) (hs : MonicY S m)
    (hps : Bound (axis 1) (localJac (2*d) d P S) (2*(m:ℤ)-2))
    (hv : Bound (axis 1) V b) (hb : b < 3*(m:ℤ))
    (hj : Bound (axis 1) (localJac (2*d) (3*d) P V) (2*(m:ℤ)-2)) :
    ∃ c : K, localJac (2*d) (3*d) P V = C c*(x K^(2*d)*localJac (2*d) d P S) := by
  induction hn : (b+1).toNat using Nat.strong_induction_on generalizing b V with
  | h n ih =>
    by_cases hz : V = 0
    · exact ⟨0,by simp [hz,localJac,radial]⟩
    obtain ⟨B,hB⟩ := top_exists (axis 1) hz
    have hle := hB.le hv
    obtain ⟨u,_,hu⟩ := hB.realized
    rw [wt_axis] at hu
    subst B
    obtain ⟨W,c,hw,he⟩ := peel hm hc hp hs hB (by omega) hj
    have hw' : Bound (axis 1) (localJac (2*d) (3*d) P W) (2*(m:ℤ)-2) := by
      rw [he]
      exact ((((bound_x _ _).pow _).mul hps).C_mul _).mono (by simp [axis])
    have hh := hj.sub hw'
    rw [← localJac_sub] at hh
    obtain ⟨e,hv'⟩ := ih _ (by omega) hw (by omega) hh rfl
    refine ⟨e+c,?_⟩
    rw [localJac_sub,he] at hv'
    rw [map_add,add_mul,← hv',sub_add_cancel]

end J2.Double
