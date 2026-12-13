module

public import J2.HundredEight.Slopes
public import J2.Residue.Mirror

/-! # The degree-four terminal polynomial at slope 5/3 -/

@[expose] public section
noncomputable section
namespace J2

variable {K : Type*} [Field K] {P Q : Plane K} {a b k j : ℕ}

theorem Starts.column_degree (hp : Starts P k) (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) :
    (border (reindex (inward a b) (-((a:ℤ)*k)) 1 P)).natDegree = k := by
  have ht := hp.front_height ha b
  have hd := profile_top (homogeneous_face _ _ _)
    (by decide : (1:Fin 2) ≠ 0) (by rw [inward_zero]; omega) ht.nonzero
  rw [hw.border_reindex]
  exact Nat.cast_injective (R := ℤ) (hd.unique ht)

theorem Bound.column_gap (hp : Bound (inward a b) P (-((a:ℤ)*k)))
    (h : ¬ (b:ℤ) ∣ (a:ℤ)*(k-(j:ℤ))) :
    (border (reindex (inward a b) (-((a:ℤ)*k)) 1 P)).coeff j = 0 := by
  rw [hp.border_reindex]
  by_contra hn
  obtain ⟨d,hd,he⟩ := profile_hit hn
  have ht := (mem_face_iff.mp hd).2
  rw [wt_inward,he] at ht
  exact h ⟨d 0,by linear_combination ht⟩

open Polynomial in
theorem coeff_product (A B : Polynomial K) (n : ℕ) :
    (A*B).coeff n = ∑ j ∈ Finset.range (n+1), A.coeff j*B.coeff (n-j) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A.coeff i*B.coeff j) n

namespace HundredEight.Four
open Polynomial Residue

variable [CharZero K] {J : K} {A B r : Polynomial K}

theorem no_short (ha : A.natDegree = 4) (hb : B.natDegree = 6)
    (h₀ : A.coeff 0 = 0) (h₂ : A.coeff 2 = 0) (h₃ : A.coeff 3 = 0)
    (hj : 4*A*derivative B-6*derivative A*B = C J) (hn : J ≠ 0)
    (hr : r.natDegree ≤ 2) (hd : A ∣ B-r) : False := by
  obtain ⟨L,hL⟩ := hd
  have hA : A ≠ 0 := by intro h; rw [h,natDegree_zero] at ha; contradiction
  have hB : B.coeff 6 ≠ 0 := by
    rw [← hb,coeff_natDegree,leadingCoeff_ne_zero]
    intro h; rw [h,natDegree_zero] at hb; contradiction
  have hl : L.natDegree ≤ 2 := by
    by_cases h : L = 0
    · simp [h]
    have hh := natDegree_sub_le B r
    rw [hL,natDegree_mul hA h,ha] at hh
    omega
  have hA' (i : ℕ) (hi : 4 < i) : A.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hL' (i : ℕ) (hi : 2 < i) : L.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hr' (i : ℕ) (hi : 2 < i) : r.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have ht := congrArg (fun p : Polynomial K => p.coeff 3) hL
  have hu := congrArg (fun p : Polynomial K => p.coeff 6) hL
  rw [mul_assoc,mul_assoc (6:Polynomial K)] at hj
  have e₀ := congrArg (fun p : Polynomial K => p.coeff 0) hj
  have e₆ := congrArg (fun p : Polynomial K => p.coeff 6) hj
  simp only [coeff_sub,coeff_ofNat_mul,coeff_C,coeff_product,coeff_derivative,Finset.sum_range_succ]
    at e₀ e₆ ht hu
  norm_num at e₀ e₆ ht hu
  simp (disch := decide) only [hA',hL',hr',h₀,h₂,h₃,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
    at e₀ e₆ ht hu
  have hne : A.coeff 1 ≠ 0 := fun hz => hn (by simpa [hz] using e₀.symm)
  apply mul_ne_zero (mul_ne_zero (by norm_num : (6:K) ≠ 0) hne) hB
  linear_combination e₆ + 12*A.coeff 4*ht - 12*A.coeff 1*hu

theorem terminal (h : Chart P Q 2 3 4 5 2) (t : Tie P Q 2 3 2 5 3)
    (hv : Vanishes P (x K^12*Q) 4 40 17) : False := by
  obtain ⟨U,V,hp,hb,hr⟩ := hv
  have hw := hp.zoom (by decide) hb (by decide : 0 < 5) (by decide : 0 < 3) t.first
    (by decide : 5*4+67 ≤ 3*40)
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [map_mul,map_pow,show zoom 5 3 (x K) = x K^3 from subst_x _ _,zoom_eq hq,← pow_mul,
    ← mul_assoc,← pow_add] at hw
  have ha := h.first.column_degree t.ap t.bp t.first
  have hb' := h.second.column_degree t.ap t.bp t.second
  have h₀ := t.first.column_gap (j := 0) (by decide)
  have h₂ := t.first.column_gap (j := 2) (by decide)
  have h₃ := t.first.column_gap (j := 3) (by decide)
  obtain ⟨J,hn,hj⟩ := h.equation
  have he := congrArg border (inward_source t.first t.second hj)
  rw [border_localJac] at he
  norm_num at hw ha hb' he h₀ h₂ h₃ hr
  obtain ⟨r,c,_,hd,ht,hdv⟩ := hw.lead (by decide : 66 < 67) ha (by
    intro hz; rw [hz,natDegree_zero] at ha; contradiction)
    (by rw [mul_zero,sub_zero] : _-_*0 = x K^66*_)
  have hdeg : r.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases hh : 4 ≤ j
    · exact (degree_lt_iff_coeff_zero r 4).mp hd j hh
    rw [show j = 3 by omega,ht,show (66:ℕ) = 3*17+5*3 from rfl,
      entry_zoom 5 (by decide : 0 < 3),hr,zero_mul]
  refine no_short ha hb' h₀ h₂ h₃ (J := (3:K)*J) ?_
    (mul_ne_zero (by norm_num) hn) hdeg hdv
  rw [map_mul]
  linear_combination he

variable [IsAlgClosed K] {f : Polynomial K} {R H : Plane K} {z : K}

theorem no_four_of (h : Double.Column 4 3 8 4 P Q f J) (hw : Vanishes P Q 8 40 5) : False := by
  obtain ⟨H,hc,t,hs,hv,z,hz,ho⟩ := four h hw
  have cut : Cut 2 3 4 3 4 1 2 4 5 := by constructor <;> decide
  have hh := hc.child t cut hs z ho (by decide)
  have hz' := hh.first.ord
  rw [centerFace,border_subst,map_add,border_y,border_C,← rootMultiplicity_eq_natTrailingDegree] at hz'
  obtain ⟨U,V,hp,hb,hr⟩ := hv
  have hw := hp.zoom (by decide) hb t.ap t.bp t.first (by decide : 1*8+40 ≤ 2*40)
  have hd := hc.first.column_degree t.ap t.bp t.first
  have h₁ : entry (zoom 1 2 V) 17 (4+4-1) = 0 :=
    (entry_zoom 1 (by decide : 0 < 2) V 5 7).trans hr
  obtain ⟨Y,W,hW,hY,hw'⟩ := hw.mirror_split (by decide : 0 < 4) hd
    (mirror_half (m := 8) t.first (by decide)) (mirror_zoom Q) hz hz'
    (by decide) (by decide : 17 < 40) (by decide) h₁
  have hq := t.second
  rw [← Nat.cast_mul] at hq
  rw [zoom_eq hq] at hW
  have hV := hW.shift z
  have hY' : border (center z Y) = X^4 := by
    rw [border_center,hY,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
  have hZ := (shift_entry hW.low (by decide) z 17).trans hw'
  rw [center,map_mul,map_pow,subst_x] at hV
  obtain ⟨U',V',path,h',t'⟩ := double_terminal hh
  apply terminal h' t'
  refine Vanishes.padded ?_ (by decide) path
  norm_num at hV ⊢
  exact ⟨_,_,hV,hY',hZ⟩

theorem no_four (h : Double.Strip 4 3 8 4 5 P Q R f J) : False := by
  have hr := h.vanish (E := 72) (F := 108) (i := 5) (u := 40) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hw : Vanishes P Q 8 40 5 := h.focus (by decide) (by decide) (by decide) (by decide)
    (by decide) hr (by intro j hj hj'; interval_cases j <;> decide +kernel)
  exact no_four_of h.toColumn hw

theorem exclude28_four (h : Branch P Q H z 36 2 3 28 8 4 1 4 3 4) : False := by
  have hz := h.col_zero
  obtain ⟨_,_,_,_,_,h'⟩ := Double.strip h (γ := 5) rfl (by decide) (by omega)
  exact no_four h'

end HundredEight.Four
end J2
