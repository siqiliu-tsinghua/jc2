module

public import J2.ThreeEightyFour.TwelveAngles
public import J2.GD.Triples.Factor

/-! # The square gap and the sevenfold contacts at a pair of triple roots -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
open GD GD.Triples

variable {A B R S : K[X]} {c : K}

structure Model (n : ℕ) (A L R : K[X]) (c : K) : Prop where
  am : A.Monic
  lm : L.Monic
  rm : R.Monic
  da : A.natDegree = n
  dl : L.natDegree + 3*n = 12
  dr : R.natDegree = 6+2*n
  cn : c ≠ 0
  eqn : 7*derivative A*L*R+A*derivative L*R-2*A*L*derivative R = C c
  gap : (R^2-A^7*L).natDegree + 5 = 4*n

omit [IsAlgClosed K] in
theorem model_of_clock (h : Clock 3 2 (A^3*L) (A*L*R) c)
    (ha : A.Monic) (hl : L.Monic) (hr : R.Monic)
    (da : A.natDegree = n) (dl : L.natDegree + 3*n = 12) :
    Model n A L R c := by
  have hd : (A^3*L).natDegree = 12 := by rw [(ha.pow 3).natDegree_mul hl,natDegree_pow,da];omega
  have hs : 1 < (A*L*R).natDegree := by
    rw [(ha.mul hl).natDegree_mul hr,ha.natDegree_mul hl,da]
    omega
  have he := h.degree (by omega) hs
  rw [hd] at he
  have hd' : (A*L*R).natDegree = 18 := by omega
  obtain ⟨hn,hg⟩ := h.gap_degree ((ha.pow 3).mul hl) ((ha.mul hl).mul hr) (by omega) hs
  rw [hd'] at hg
  rw [(ha.mul hl).natDegree_mul hr,ha.natDegree_mul hl,da] at hd'
  refine ⟨ha,hl,hr,da,dl,by omega,h.source,?_,?_⟩
  · have ht := h.eqn
    rw [derivative_mul,derivative_pow,derivative_mul,derivative_mul] at ht
    norm_num [map_ofNat] at ht
    apply mul_left_cancel₀ h.nz
    linear_combination ht
  have hh : (A*L*R)^2-(A^3*L)^3 = (A*L)^2*(R^2-A^7*L) := by ring
  rw [hh] at hn hg
  rw [natDegree_mul ((ha.mul hl).pow 2).ne_zero (right_ne_zero_of_mul hn),
    natDegree_pow,ha.natDegree_mul hl,da] at hg
  omega

theorem Column.model (h : Column P Q f J) :
    ∃ L R : K[X], ∃ c : K, f = nodes (group f 3)^3*L ∧
      Model (group f 3).card (nodes (group f 3)) L R c := by
  obtain ⟨S,hS⟩ := h.clock
  have he : Clock 3 2 f S ((1:K)/2) := by
    refine ⟨by decide,by decide,hS.nz,by norm_num,?_⟩
    have he := hS.eqn
    norm_num at he
    have ht : C ((1:K)/2)*2 = 1 := by
      rw [← map_ofNat C 2,← map_mul,div_mul_cancel₀ _ (by norm_num),map_one]
    apply mul_left_cancel₀ (show (2 : K[X]) ≠ 0 by norm_num)
    linear_combination he - f*ht
  obtain ⟨L,hl,hf,hr⟩ := GD.Triples.split h.monic (Finset.nodup_toList (group f 3))
    (fun t ht => (mem_group (by decide : 0 < 3)).mp (Finset.mem_toList.mp ht))
    (fun t ht => h.orders t (fun he => ht (Finset.mem_toList.mpr ((mem_group (by decide)).mpr he))))
  have ha : core (group f 3).toList = nodes (group f 3) := by
    unfold core nodes
    rw [← List.prod_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  rw [ha] at hf hr
  have hh := he.normalize
  rw [show unitLeading f = f by rw [unitLeading,h.monic.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  rw [hr] at hs
  obtain ⟨R,hR⟩ := hs
  have hm := ((nodes_monic _).mul hl).of_mul_monic_left
    (show (nodes (group f 3)*L*R).Monic by rw [← hR];exact unit_monic he.nonzero)
  have hd := h.degree
  rw [hf,((nodes_monic _).pow 3).natDegree_mul hl,natDegree_pow,nodes_degree] at hd
  rw [hf,hR] at hh
  exact ⟨_,_,_,hf,model_of_clock hh (nodes_monic _) hl hm (nodes_degree _) (by omega)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem Model.value (h : Model n A L R c) (hz : A.eval z = 0) :
    7*(derivative A).eval z*L.eval z*R.eval z = c := by
  have he := congrArg (eval z) h.eqn
  simpa only [eval_sub,eval_add,eval_mul,eval_ofNat,eval_C,hz,mul_zero,zero_mul,
    add_zero,sub_zero] using he

omit [CharZero K] [IsAlgClosed K] in
theorem Model.mark (h : Model 2 ((X-C z)*(X-C w)) L R c)
    (hf : f = ((X-C z)*(X-C w))^3*L) :
    7*amplitude f 3 z*R.eval z = (z-w)^2*c := by
  have he := h.value (z := z) (by simp)
  simp [derivative_mul] at he
  rw [mul_pow,mul_assoc] at hf
  rw [amplitude_factor hf,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
  linear_combination (z-w)^2*he

structure Contact (R B : K[X]) (u : K) : Prop where
  dr : R.natDegree = 10
  db : B.natDegree = 3
  zero : R.eval 0 = 1
  one : R.eval 1 = u
  eighth : u^8 = -1
  left : X^7 ∣ R^2-B
  right : (X-C 1)^7 ∣ R^2-B

omit [IsAlgClosed K] in
theorem normalize (h : Model 2 ((X-C z)*(X-C w)) L R c)
    (hf : f = ((X-C z)*(X-C w))^3*L)
    (hp : (amplitude f 3 z)^8 = -(amplitude f 3 w)^8) (hne : z ≠ w) :
    ∃ S B : K[X], ∃ u : K, Contact S B u := by
  have hv := h.mark hf
  have hk := h
  rw [mul_comm (X-C z) (X-C w)] at hk hf
  have ht := hk.mark hf
  rw [sub_sq_comm] at ht
  have ht' := hv.trans ht.symm
  have hu : amplitude f 3 z*R.eval z = amplitude f 3 w*R.eval w :=
    mul_left_cancel₀ (by norm_num : (7:K) ≠ 0) (by rw [← mul_assoc,← mul_assoc];exact ht')
  have hn := mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne)) h.cn
  have hz : R.eval z ≠ 0 := right_ne_zero_of_mul (hv.trans_ne hn)
  have hw : amplitude f 3 w ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (ht.trans_ne hn))
  let T := C (w-z)*X+C z
  let B := R^2-((X-C z)*(X-C w))^7*L
  have hd : T.natDegree = 1 :=
    natDegree_linear (sub_ne_zero.mpr hne.symm)
  have hd' : B.natDegree = 3 := by have hh := h.gap;unfold B;omega
  let a := (R.eval z)⁻¹
  have ha : a ≠ 0 := inv_ne_zero hz
  have he : (C a*R.comp T)^2-C (a^2)*B.comp T =
      (X*(X-C 1))^7*(C (a^2)*(C (w-z)^2)^7*L.comp T) := by
    unfold B
    rw [sub_comp,pow_comp,mul_comp,pow_comp,mul_comp,sub_comp,sub_comp,X_comp,C_comp,C_comp]
    rw [show T-C z = C (w-z)*X from add_sub_cancel_right _ _,
      show T-C w = C (w-z)*(X-C 1) by unfold T;rw [map_sub,map_one];ring,map_pow]
    ring
  refine ⟨C a*R.comp T,C (a^2)*B.comp T,R.eval w/R.eval z,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [natDegree_C_mul ha,natDegree_comp,h.dr,hd]
  · rw [natDegree_C_mul (pow_ne_zero _ ha),natDegree_comp,hd',hd]
  · simp [T,a,hz]
  · rw [eval_mul,eval_C,eval_comp,show T.eval 1 = w by simp [T],div_eq_mul_inv,mul_comm]
  · have hh := congrArg (fun x : K => x^8) hu
    rw [mul_pow,mul_pow,hp] at hh
    rw [div_pow,div_eq_iff (pow_ne_zero _ hz)]
    apply mul_left_cancel₀ (pow_ne_zero 8 hw)
    linear_combination -hh
  · rw [he,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  rw [he,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem Column.contact (h : Column P Q f J) (hn : (group f 3).card = 2) :
    ∃ S B : K[X], ∃ u : K, Contact S B u := by
  obtain ⟨z,w,hne,hz⟩ := Finset.card_eq_two.mp hn
  obtain ⟨L,R,c,hf,hm⟩ := h.model
  rw [hn] at hm
  have he : nodes (group f 3) = (X-C z)*(X-C w) := by
    simp [hz,nodes,hne]
  rw [he] at hf hm
  exact normalize hm hf (h.pair hz hne) hne

end J2.ThreeEightyFour.Twelve
