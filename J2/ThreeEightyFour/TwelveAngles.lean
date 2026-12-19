module

public import J2.ThreeEightyFour.IntegralTwelve
public import J2.Small360.Shift
public import J2.Twin.Quadratic
import J2.Poles.Forced
import J2.Residue.ReadZoom
import J2.Poles.NestedSplit

/-! # A linear test fixes each translated triple angle -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.Twelve
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H U V G : Plane K} {z w a b J v : K} {f L : K[X]} {i j n : ℕ}

open scoped Classical
variable {A B R : K[X]} {u t : K}

omit [IsAlgClosed K] [CharZero K] in
theorem reflect (h : Amplitude A B 0) :
    Amplitude (A.comp (-X)) (B.comp (-X)) 0 := by
  obtain ⟨R,hr,hc,T,he⟩ := h
  refine ⟨R.comp (-X),?_,?_,T.comp (-X),by rw [← sub_comp,he,mul_comp]⟩
  · simpa [natDegree_comp] using hr
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one,zero_mul,
    show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,hc,zero_mul]
  simp

omit [IsAlgClosed K] in
theorem centered (h : EndForm 2 3 3 1 A B u J) (hu : u ≠ 0) (hj : J ≠ 0)
    (hv : Amplitude A (X*B) 0) : EndForm 2 3 3 2 A B u J := by
  obtain ⟨t,_,he⟩ := Small360.reduce_terminal h hu hj (.inl rfl)
  let P := A.comp (X+C t)
  let Q := B.comp (X+C t)
  have hp : P.comp (-X) = P := by
    ext i
    rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff]
    by_cases hi : i ≤ 6
    · by_cases hh : 2 ∣ 6-i
      · interval_cases i <;> norm_num <;> exact absurd hh (by decide)
      rw [show P.coeff i = 0 from he.first i hi hh]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt (show P.natDegree = 6 from he.da)
      (not_le.mp hi))]
    simp
  have hq : Q.comp (-X) = -Q := by
    ext i
    rw [show (-X : K[X]) = C (-1)*X by simp,comp_C_mul_X_coeff,coeff_neg]
    by_cases hi : i ≤ 9
    · by_cases hh : 2 ∣ 9-i
      · interval_cases i <;> norm_num <;> exact absurd hh (by decide)
      rw [show Q.coeff i = 0 from he.second i hi hh]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt (show Q.natDegree = 9 from he.db)
      (not_le.mp hi))]
    simp
  have hh : Amplitude P ((X+C t)*Q) 0 := by
    simpa only [mul_comp,X_comp] using Small360.amp_shift hv t
  have hr := reflect hh
  rw [hp,mul_comp,add_comp,X_comp,C_comp,hq] at hr
  have hs := hh.sub hr
  rw [sub_zero,show (X+C t)*Q-(-X+C t)*(-Q) = C (2*t)*Q by rw [map_mul,map_ofNat];ring] at hs
  by_cases ht : t = 0
  · simpa [ht] using he
  have ht' : 2*t ≠ 0 := by exact mul_ne_zero (by norm_num) ht
  have hv' := hs.scale (2*t)⁻¹
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ht',map_one,one_mul,mul_zero] at hv'
  have hl := Small360.triple_law he hu hj (.inr rfl) hv'
  norm_num [hj] at hl

abbrev lower (P : Plane K) (z : K) := initialCol (center z P) 1 1 6
abbrev upper (Q : Plane K) (z : K) := initialCol (center z Q) 1 1 9

theorem angle_of_face (h : Face 2 3 4 6 12 P Q f J) (hz : z ∈ group f 3) :
    Tie (center z P) (center z Q) 2 3 3 1 1 ∧ amplitude f 3 z ≠ 0 ∧
    EndForm 2 3 3 1 (lower P z) (upper Q z) (amplitude f 3 z) J := by
  have hr := (mem_group (by decide : 0 < 3)).mp hz
  have hc := h.chart hr (by decide)
  obtain ⟨U,V,path,h',t⟩ := hc.forced (a := 1) (b := 1) (by decide +kernel) (by decide) rfl
  obtain ⟨rfl,rfl⟩ := Sixfold.same path t le_rfl
  obtain ⟨g,hg,hn⟩ := order_factor h.monic.ne_zero z
  rw [hr] at hg
  rw [amplitude_factor hg]
  refine ⟨t,hn,?_⟩
  simpa using t.endForm h' path h.first h.second (h.centered z) hg
    (d := 1) rfl (by decide) rfl

theorem Column.angle (h : Column P Q f J) (hz : z ∈ group f 3) :
    Tie (center z P) (center z Q) 2 3 3 1 1 ∧ amplitude f 3 z ≠ 0 ∧
    EndForm 2 3 3 1 (lower P z) (upper Q z) (amplitude f 3 z) J :=
  angle_of_face h.toFace hz

theorem Column.read (h : Column P Q f J) (hz : z ∈ group f 3) (hj : j ≤ 2)
    (he : A = (X-C z)^j*R)
    (hw : Value (center z P) (center z (vertical A*Q)) 6 128 (4+j) v) :
    Amplitude (lower P z) (C (R.eval z)*(X^j*upper Q z)) v := by
  obtain ⟨t,_,ha⟩ := h.angle hz
  let W := zoom 1 1 (center z (vertical R))
  have he' : zoom 1 1 (center z (vertical A*Q)) =
      x K^(j+9)*(W*(y K^j*focus 1 1 9 (center z Q))) := by
    have hu : zoom 1 1 (center z (vertical (X-C z))) = x K*y K := by
      simp [center,zoom]
    rw [he,map_mul,map_mul,map_mul,map_pow,map_mul,map_mul,map_pow,map_pow,hu,zoom_eq t.second,
      mul_pow,pow_add]
    unfold W focus
    ring_nf
  have hr := hw.zoom_to (j := 0) (M := 1) (by decide) (by decide : 0 < 1)
    (by decide : 0 < 1) t.first he' (by omega) (by omega)
  obtain ⟨S,hs,hu,hv⟩ := hr.read_zero (by decide) (by decide) ha.da
  rw [map_mul,map_mul,map_pow,border_y,show border W = C (R.eval z) by
    rw [show W = _ from rfl,zoom_border (by decide) (by decide),border_center,
      border_vertical,eval_comp,eval_add,eval_X,eval_C,zero_add]] at hv
  refine ⟨S,?_,?_,hv⟩
  · rw [ha.da]
    by_cases hn : S = 0
    · simp [hn]
    exact (natDegree_lt_iff_degree_lt hn).mpr hs
  rw [← coeff_natDegree,ha.da]
  exact hu

theorem Column.sum (h : Column P Q f J) (A : K[X]) (hi : 4 < i) (hl : i ≤ 6) (hi' : i+A.natDegree ≤ 10) :
    ∃ g : K → K, (∑ z ∈ group f 3, g z) = 0 ∧
      ∀ z ∈ group f 3, Value (center z P) (center z (vertical A*Q)) 6 128 i (g z) := by
  obtain ⟨g,hs,hw⟩ := (h.vanish A i hi hi').root_sum (r := 2) (m := 12) (c := 1)
    (by rw [map_one,one_mul,h.first]) one_ne_zero h.monic h.degree (by decide)
    (by decide) (by omega)
  refine ⟨g,?_,?_⟩
  · rw [← hs,group]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro t ht hne
    have hm := (GD.root_mem h.monic.ne_zero).mp ht
    have hc := h.orders t (fun ht' => hne (Finset.mem_filter.mpr ⟨ht,ht'⟩))
    have he : f.rootMultiplicity t = 1 := by omega
    have hv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp hm)
    rw [he] at hv
    exact weight_early (h.toFace.chart he (by decide)) (by decide +kernel)
      (a := 7) (b := 2) (by decide) rfl (by omega) (by decide) hv
  intro t ht
  have he := (mem_group (by decide : 0 < 3)).mp ht
  have hv := hw t ((rootMultiplicity_pos h.monic.ne_zero).mp (by omega))
  rwa [he] at hv

theorem Column.even (h : Column P Q f J) (hn : (group f 3).card ≤ 3) (hz : z ∈ group f 3) :
    EndForm 2 3 3 2 (lower P z) (upper Q z) (amplitude f 3 z) J := by
  let s := (group f 3).erase z
  let A := (X-C z)*nodes s^2
  have ha : A.natDegree ≤ 5 := by
    have hs : s.card ≤ 2 := by rw [show s = _ from rfl,Finset.card_erase_of_mem hz];omega
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_pow,nodes_degree];omega)
  obtain ⟨g,hg,hw⟩ := h.sum A (i := 5) (by decide) (by decide) (by omega)
  rw [Finset.sum_eq_single_of_mem z hz] at hg
  · obtain ⟨_,hu,he⟩ := h.angle hz
    have hv := h.read hz (j := 1) (R := nodes s^2) (by decide) (by rw [pow_one]) (hw z hz)
    have hc : (nodes s^2).eval z ≠ 0 := by
      rw [eval_pow]
      exact pow_ne_zero _ (nodes_eval (by simp [s]))
    have ht := hv.scale ((nodes s^2).eval z)⁻¹
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul,hg,mul_zero,pow_one] at ht
    exact centered he hu h.jn ht
  intro w hw' hwz
  have hs := nodes_split (s := s) (Finset.mem_erase.mpr ⟨hwz,hw'⟩)
  let T := (X-C z)*((X-C w)*nodes (s.erase w)^2)
  have ht : A = (X-C w)^1*T := by unfold A T;rw [hs];ring
  have ht' : T.eval w = 0 := by simp [T]
  have hv := h.read hw' (j := 1) (by decide) ht (hw w hw')
  rw [ht',map_zero,zero_mul] at hv
  exact hv.unique (Amplitude.small (by rw [(h.angle hw').2.2.da,natDegree_zero];decide))

theorem Column.square_test (h : Column P Q f J) (hn : (group f 3).card ≤ 3) (hz : z ∈ group f 3)
    (he : A = (X-C z)^2*R) (hr : R.eval z ≠ 0)
    (hw : Value (center z P) (center z (vertical A*Q)) 6 128 6 v) :
    24696*v^7*(amplitude f 3 z)^8 = -J^3*(R.eval z)^7 := by
  have he' := h.even hn hz
  have ht := (h.read hz (j := 2) (by decide) he hw).scale (R.eval z)⁻¹
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hr,map_one,one_mul] at ht
  obtain ⟨S,hS,ha,hb⟩ := Small360.amp_term ht (m := 6) he'.da
  have hl := he'.quadratic_law h.jn hS ha hb
  field_simp at hl
  linear_combination hl

theorem Column.pair (h : Column P Q f J) (hz : group f 3 = {z,w}) (hne : z ≠ w) :
    (amplitude f 3 z)^8 = -(amplitude f 3 w)^8 := by
  have hn : (group f 3).card ≤ 3 := by rw [hz];simp [hne]
  let A := (X-C z)^2*(X-C w)^2
  have hd : A.natDegree ≤ 4 :=
    natDegree_mul_le.trans (by simp)
  obtain ⟨g,hg,hw⟩ := h.sum A (i := 6) (by decide) (by decide) (by omega)
  have hz₀ : z ∈ group f 3 := by simp [hz]
  have hw₀ : w ∈ group f 3 := by simp [hz]
  have he := h.square_test hn hz₀ (R := (X-C w)^2) rfl (by simp [sub_ne_zero.mpr hne]) (hw z hz₀)
  have he' := h.square_test hn hw₀ (R := (X-C z)^2) (mul_comm ..)
    (by simp [sub_ne_zero.mpr hne.symm]) (hw w hw₀)
  rw [hz,Finset.sum_pair hne] at hg
  rw [eval_pow,eval_sub,eval_X,eval_C] at he he'
  rw [eq_neg_of_add_eq_zero_left hg,neg_pow] at he
  rw [sub_sq_comm] at he'
  have hv : g w ≠ 0 := by
    intro hv
    simp [hv,h.jn,sub_ne_zero.mpr hne] at he'
  apply mul_left_cancel₀ (show (24696:K)*(g w)^7 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  linear_combination he'-he

end J2.ThreeEightyFour.Twelve
