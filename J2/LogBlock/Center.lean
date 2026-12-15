module

public import J2.LogBlock.Rigid

/-! # Exact centering of moving logarithmic blocks -/

@[expose] public section
noncomputable section
namespace J2.LogBlock
open Polynomial IsLocalRing

variable {K R : Type*} [Field K] [CommRing R] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {P Q U V A B : O[X]} {a b c ρ : O} {i j e n m : ℕ}

theorem Block.shift {p q u : R[X]} {d : R} (h : Block 0 p q d u) (t : R) :
    Block 0 (taylor t p) (taylor t q) d (taylor t u) := by
  refine ⟨by decide,leadingCoeff_taylor .. |>.trans h.first,
    leadingCoeff_taylor .. |>.trans h.second,?_,?_⟩
  · have hr := h.regular.map (compRingHom (X+C t))
    simpa only [product,pow_zero,one_mul,map_mul,coe_compRingHom,taylor_apply] using hr
  have he := congrArg (compRingHom (X+C t)) h.equation
  simp only [density,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,
    map_sub,map_mul,map_ofNat,coe_compRingHom,C_comp] at he
  simp only [density,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero,taylor_apply,
    derivative_comp,map_add,derivative_X,derivative_C,map_mul,map_ofNat]
  exact he

theorem taylor_next {p : R[X]} (hp : p.Monic) (hd : p.natDegree = n+1) (t : R) :
    (taylor t p).coeff n = (↑(n+1:ℕ):R)*t+p.coeff n := by
  have hv : (hasseDeriv n p).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le ..).trans (by omega)
  rw [taylor_coeff,eq_X_add_C_of_natDegree_le_one hv,eval_add,eval_mul,eval_X,eval_C,eval_C,
    hasseDeriv_coeff,hasseDeriv_coeff,zero_add,Nat.one_add,Nat.choose_succ_self_right,
    Nat.choose_self,Nat.cast_one,one_mul,
    show p.coeff n.succ = 1 by simpa only [hd] using hp.coeff_natDegree,mul_one]

theorem recenter {z : E} (hp : P.Monic) (hr : P.map red = (X+C z)^n)
    (hn : (n:E) ≠ 0) :
    ∃ a : O, red a = z ∧ Centered 0 (taylor (-a) P) := by
  have hd : P.natDegree = n := by
    rw [← hp.natDegree_map red,hr,natDegree_pow,natDegree_X_add_C,mul_one]
  cases n with
  | zero => simp at hn
  | succ n =>
    have hu : IsUnit (↑(n+1:ℕ):O) :=
      (residue_ne_zero_iff_isUnit _).mp (by rw [map_natCast];exact hn)
    obtain ⟨a,ha⟩ := (hu.dvd : (↑(n+1:ℕ):O) ∣ P.coeff n)
    refine ⟨a,?_,?_⟩
    · apply mul_left_cancel₀ hn
      rw [← map_natCast red,← map_mul,← ha,← coeff_map,hr,coeff_X_add_C_pow,
        Nat.choose_succ_self_right,map_natCast,Nat.add_sub_cancel_left,pow_one,mul_comm]
    intro _
    rw [natDegree_taylor,hd,Nat.add_sub_cancel,taylor_next hp hd,ha,mul_neg,neg_add_cancel]
    exact ⟨hn,rfl⟩

theorem centered_map {z : E} (hr : P.map red = (X+C z)^n) (ha : red a = z) :
    (taylor (-a) P).map red = X^n := by
  rw [map_taylor,map_neg,ha,hr,taylor_apply,pow_comp,add_comp,X_comp,C_comp,map_neg,
    neg_add_cancel_right]

/-- Shift by the mean of the first block, before comparing its coefficients. -/
theorem Block.center [IsAlgClosed K] {z : E} (h : Block 0 P Q b U)
    (hp : P.map red = (X+C z)^i) (hq : Q.map red = (X+C z)^j)
    (hi : (i:E) ≠ 0) (hb : red b = 0) (hn : b ≠ 0) (hd : 1 < i+j) :
    ∃ (a : O) (F G H : O[X]), red a = z ∧ P = taylor a F ∧ F.natDegree = i ∧
      G.natDegree = j ∧ Centered 0 F ∧ Nonempty (Zoom 0 F G b H) := by
  obtain ⟨a,ha,hc⟩ := recenter h.first hp hi
  have hf := centered_map hp ha
  have hg := centered_map hq ha
  have hs := h.shift (-a)
  have df : (taylor (-a) P).natDegree = i := by
    rw [← hs.first.natDegree_map red,hf,natDegree_X_pow]
  have dg : (taylor (-a) Q).natDegree = j := by
    rw [← hs.second.natDegree_map red,hg,natDegree_X_pow]
  refine ⟨a,_,_,_,ha,?_,df,dg,hc,hs.zoom (by rwa [df]) (by rwa [dg]) hb hn ?_⟩
  · rw [taylor_taylor,add_neg_cancel,taylor_zero]
  rw [height,df,dg]
  omega

theorem Block.fixed [IsAlgClosed K] (h : Block 1 P Q b U)
    (hp : P.map red = X^i) (hq : Q.map red = X^j)
    (hb : red b = 0) (hn : b ≠ 0) (hd : 0 < i+j) :
    P.natDegree = i ∧ Q.natDegree = j ∧ Nonempty (Zoom 1 P Q b U) := by
  have df : P.natDegree = i := by rw [← h.first.natDegree_map red,hp,natDegree_X_pow]
  have dg : Q.natDegree = j := by rw [← h.second.natDegree_map red,hq,natDegree_X_pow]
  exact ⟨df,dg,h.zoom (by rwa [df]) (by rwa [dg]) hb hn (by rw [height,df,dg];omega)⟩

end J2.LogBlock
