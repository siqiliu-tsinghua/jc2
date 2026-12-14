module

public import J2.Moment.SecondPoint
public import J2.Residue.Unpad

/-! # Doubled order for the first moment when the ordinary residue vanishes -/

@[expose] public section
noncomputable section
namespace J2.Moment
open Residue

variable {K : Type*} [Field K] {P Q B D R S : Plane K} {m k E F i N : ℕ} {c : ℤ}

private theorem shift_double {a b j : ℕ} (h : ((E:ℤ)+i-F)*k < 2*E)
    (hk : 0 < k) (hb : 0 < b) (hle : a*k ≤ b*E) (hj : j+a = b*i+a*(k-1)) :
    ((↑(b*E-a*k:ℕ):ℤ)+↑j-↑(b*F:ℕ))*k < 2*↑(b*E-a*k:ℕ) := by
  have he : (j:ℤ) = ↑(b*i+a*(k-1):ℕ)-a := eq_sub_of_add_eq (by exact_mod_cast hj)
  rw [he,Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,
    Nat.cast_mul,Nat.cast_sub hk,Nat.cast_one,Nat.cast_mul]
  linear_combination (b:ℤ) * h

private theorem zoom_zeroes {a b j : ℕ} (hb : 0 < b) (hj : j+a = b*i+a*(k-1))
    (h : ∀ n ≤ i, entry R n (k-1) = 0) :
    ∀ n ≤ j, entry (zoom a b R) n (k-1) = 0 := by
  have hd : Polynomial.X^(i+1) ∣ slice R (k-1) := Polynomial.X_pow_dvd_iff.mpr
    fun n hn => (slice_coeff ..).trans (h n (by omega))
  have hu : Polynomial.X^(j+1) ∣ slice (zoom a b R) (k-1) := by
    have hv := map_dvd (Polynomial.expand K b) hd
    rw [map_pow,Polynomial.expand_X,← pow_mul,mul_add,mul_one] at hv
    rw [slice_zoom]
    apply dvd_trans (pow_dvd_pow _ (show j+1 ≤ a*(k-1)+(b*i+b) by omega))
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) hv
  intro n hn
  rw [← slice_coeff]
  exact Polynomial.X_pow_dvd_iff.mp hu n (by omega)

variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem positive (h : Piece P (y K*Q) B S k N)
    (hk : 0 < k) (hs : Ratio P Q E F c) (hc : c*k ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*k < 2*E) (hn : entry S i (k-1) ≠ 0) : 0 < E := by
  by_contra! hle
  have he : E = 0 := by omega
  apply Ratio.endpoint h hk (by omega : i < N) hn (hs.multiply _) hc _ he
  omega

set_option maxHeartbeats 650000 in
private theorem centered_second (h : Piece P Q B R k N) (g : Piece P (y K*Q) B S k N)
    (he : border B = Polynomial.X^k) (hk : 0 < k)
    (hs : Ratio P Q E F c) (hc : c*k ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*k < 2*E) (h₀ : ∀ j ≤ i, entry R j (k-1) = 0)
    (hn : entry S i (k-1) ≠ 0) : False := by
  induction k using Nat.strong_induction_on generalizing P Q B R S N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R S N i F c with
    | h E id =>
      have hE := positive g hk hs hc hi hh hn
      have hp := h.starts hk he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hp hk hE
      have hN := shift_precision hi hb hle
      have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
      have hg := g.zoom hk he ha hb hw (show a*k+(b*N-a*k) ≤ b*N by omega)
      rw [map_mul,show zoom a b (y K) = x K^a*y K from subst_y _ _,mul_assoc] at hg
      have hn' : entry (zoom a b S) (b*i+a*(k-1)) (k-1) ≠ 0 := by
        rw [entry_zoom _ hb]; exact hn
      have ha' : a ≤ b*i+a*(k-1) := by
        by_contra! hlt
        exact hn' (hg.cancel (by omega) (dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _))
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' ha'
      obtain ⟨n,hN'⟩ := Nat.exists_eq_add_of_le (show a ≤ b*N-a*k by omega)
      rw [hN'] at hg
      obtain ⟨T,hT,hpad⟩ := hg.unpad
      rw [hpad,hj,entry_pad] at hn'
      have hN₁ : j+2*(b*E-a*k) < n := by omega
      have hh' := shift_double hh hk hb hle hj.symm
      have hu := h.zoom hk he ha hb hw (show a*k+n ≤ b*N by omega)
      have hs' := hs.change hp hk hc hle hw
      have hc' := shift_excess hc hle
      have hE' := positive hT hk hs' hc' hN₁ hh' hn'
      obtain ⟨z,l,D,U,V,hl,hlk,_,hz,hU,hV,hD,hZ,hv⟩ :=
        second_point hu hT hk hs' hc' hN₁ hh' (zoom_zeroes hb hj.symm h₀) hn'
      have hhs := shrink_two hh' hl hlk
      have hcs := less_count hc' hlk
      have hjs := hs'.centered z
      rcases hlk.eq_or_lt with rfl|hlt
      · obtain ⟨hcop,hwide⟩ := ht (by omega)
        have heq := integer_of_full hp hk ha hb hcop hwide hw hz
        have hslt : b*E-a*l < E := by rw [heq,one_mul]; have := Nat.mul_pos ha hl; omega
        exact id _ hslt hU hV hD hjs hcs hN₁ hhs hZ hv
      exact ik _ hlt hU hV hD hl hjs hcs hN₁ hhs hZ hv

theorem second_order (h : Piece P Q B R m N) (g : Piece P (y K*Q) B S m N)
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*m < 2*E) (h₀ : ∀ j ≤ i, entry R j (m-1) = 0) :
    entry S i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,_,_,_,hk,hkm,_,_,hU,hV,hD,hZ,hv⟩ :=
    second_point h g hm hs hc hi hh h₀ hn
  exact centered_second hU hV hD hk (hs.centered z) (less_count hc hkm) hi
    (shrink_two hh hk hkm) hZ hv

end J2.Moment
