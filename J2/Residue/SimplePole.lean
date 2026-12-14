module

public import J2.Residue.Two

/-! # Reading a simple pole after removing a polynomial part -/

@[expose] public section
noncomputable section
namespace J2.Residue
open Polynomial

variable {K : Type*} [Field K] {P Q G H B R : Plane K} {m i N : ℕ} {v e : K}

theorem Piece.sub_multiple (h : Piece P Q B R m N) (H : Plane K) :
    Piece P (Q-P*H) B R m N := by
  obtain ⟨V,L,Z,T,hc,hp,hq⟩ := h.data
  exact ⟨h.monic,h.low,V,L-V*H,Z,T-Z*H,hc,hp,by linear_combination hq-H*hp⟩

theorem Value.unpad (h : Value P (x K^i*Q) m N i v) (hi : i < N) :
    Value P Q m (N-i) 0 v := by
  obtain ⟨B,R,hw,hb,hr⟩ := h
  have he : Piece P (x K^i*Q) B R m (i+(N-i)) := by rwa [Nat.add_sub_of_le hi.le]
  obtain ⟨S,hs,rfl⟩ := he.unpad
  exact ⟨B,S,hs,hb,by rw [← entry_pad S 0 _ i,zero_add]; exact hr⟩

theorem simple_eval {f g p q r : Polynomial K} (hf : f.eval 0 ≠ 0)
    (hg : g.eval 0 ≠ 0) (he : f*q = X^m*g*C e) (hq : q = r*g+p*X^(m+1)) :
    f.eval 0*r.coeff m = e := by
  have ha : IsCoprime X f := by simpa using coprime_linear hf
  have hb : IsCoprime X g := by simpa using coprime_linear hg
  have hd : X^m ∣ q := ha.pow_left.dvd_of_dvd_mul_left (he ▸
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [hq] at hd
  have hr := hb.pow_left.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega : m ≤ m+1)) p)).mp hd)
  obtain ⟨D,rfl⟩ := hr
  have hh : f*(D*g+p*X) = g*C e := by
    apply mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R := K)))
    linear_combination he-f*hq
  have hu := congrArg (Polynomial.eval 0) hh
  rw [eval_mul,eval_add,eval_mul,eval_mul,eval_X,mul_zero,add_zero,eval_mul,eval_C] at hu
  rw [coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_zero_eq_eval_zero]
  exact mul_right_cancel₀ hg (by linear_combination hu)

theorem Value.simple_zero (h : Value P Q (m+1) N 0 v) (hn : 0 < N)
    (hz : (border G).coeff 0 = 0) (hu : (border G).coeff 1 ≠ 0)
    (he : border G*border Q = border P*C e) :
    (border G).coeff 1*v = e := by
  obtain ⟨B,R,hw,hb,rfl⟩ := h
  obtain ⟨V,L,Z,T,hc,hp,hq⟩ := hw.data
  have hv := eval_unit (z := (0:K)) hc (by simp [hb])
  have hp' := border_of_pad hp hn
  have hq' := border_of_pad hq hn
  rw [map_mul,hb] at hp'
  rw [map_add,map_mul,map_mul,hb] at hq'
  obtain ⟨f,hf⟩ := X_dvd_iff.mpr hz
  rw [hf,coeff_X_mul,coeff_zero_eq_eval_zero] at hu ⊢
  rw [hf,hp',pow_succ',mul_assoc,mul_assoc X,mul_assoc X] at he
  have hh := mul_left_cancel₀ X_ne_zero he
  rw [Nat.add_sub_cancel,entry,← border_coeff]
  exact simple_eval hu hv hh hq'

theorem Value.simple (h : Value P Q (m+1) N i v) (hi : i < N)
    (hz : (border G).coeff 0 = 0) (hu : (border G).coeff 1 ≠ 0)
    (he : x K^(i+1) ∣ G*(Q-P*H)-P*(MvPolynomial.C e*x K^i)) :
    (border G).coeff 1*v = e := by
  have hd : x K^i ∣ Q-P*H := by
    apply x_pow_cancel (P := G) (fun he => hu (by simp [he]))
    exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)).mp
      ((pow_dvd_pow _ (by omega : i ≤ i+1)).trans he)
  obtain ⟨W,hw⟩ := hd
  have ht : Value P (x K^i*W) (m+1) N i v := by
    obtain ⟨B,R,hb,h₀,hr⟩ := h
    rw [← hw]
    exact ⟨B,R,hb.sub_multiple H,h₀,hr⟩
  apply (ht.unpad hi).simple_zero (by omega) hz hu
  obtain ⟨T,hT⟩ := he
  have hh : G*W = P*MvPolynomial.C e+x K^1*T := by
    apply mul_left_cancel₀ (pow_ne_zero i (MvPolynomial.X_ne_zero 0 : x K ≠ 0))
    rw [hw] at hT
    linear_combination hT
  simpa only [map_mul,border_C] using border_of_pad hh (by decide)

end J2.Residue
