module

public import J2.TwentyFour396.Exterior
public import J2.Light.Inverse
import J2.Pair400.Far

/-! # Following a root of multiplicity twenty-seven to the last integral level -/

@[expose] public section
noncomputable section
namespace J2.TwentyFour396
open Polynomial Residue Poles Light

variable {K : Type*} [Field K] {P Q : Plane K} {f p q : K[X]} {J z : K} {s l n : ℕ}

theorem shorten (h : Deep l n (translateY p P)) (hd : X^l ∣ q-p) :
    Deep l n (translateY q P) := by
  have hh : x K^l ∣ along (q-p) := by simpa using map_dvd along hd
  have ht : Deep l l (along (q-p)) := (show Deep l l (x K^l) by
    simpa using (x_deep (K := K) l).pow l).dvd hh
  have hv := Bound.subst h (bound_x K (inward l 1)) ((bound_y K (inward l 1)).add ht)
  rw [translateY,subst_subst,subst_x,map_add,subst_y,subst_along,map_sub,add_assoc,
    sub_add_cancel] at hv
  exact hv

variable [CharZero K] [IsAlgClosed K]

theorem Exterior.arc (h : Exterior P Q f J)
    (hs : 0 < s) (hl : 0 < l) (he : s+l = 3)
    (hp : Bound (dir s 1) P 81) (hz : (faceCol (dir s 1) 81 P).rootMultiplicity z = 27) :
    ∃ p : K[X], p.eval 0 = z ∧ Deep l (l*27) (translateY p (reindex (dir s 1) 81 1 P)) := by
  have ht := top_of_mem hp h.sector.vertex (by norm_num [wt_idx])
  have hW : Starts (center z (reindex (dir s 1) 81 1 P)) 27 := by
    rw [← hz]
    let v : Arc K := ⟨s,1,1,y K+MvPolynomial.C z,z,by omega,by decide,by decide,
      by simp,by simp [y]⟩
    exact v.starts ht
  apply Pair400.deepen hW (by decide) hl
  intro p a b hp0 ha hb hu hw hd
  let v : Arc K := ⟨s,a,b,y K+along p,z,by omega,by omega,by omega,
    by simp [border_along,hp0],by simp [along_dy,y]⟩
  have hv := Arc.focus (v := v) (E := 27) ht (by change (s:ℤ)*27 < 81; omega) (by decide) hz hw (by
    change 0 < (b:ℤ)*(81-s*27)-a*↑(27:ℕ)
    rw [show (81:ℤ)-s*27 = ↑(l*27:ℕ) by omega,← Nat.cast_mul,← Nat.cast_mul]
    omega)
  let F := col (front (translateY p (reindex (dir s 1) 81 1 P)) 27 a b)
  have hdeg : F.natDegree = 27 := hd
  have hn : F ≠ 0 := by intro e; rw [e,natDegree_zero] at hdeg; omega
  obtain ⟨w,hw'⟩ := IsAlgClosed.exists_root F (by rw [degree_eq_natDegree hn,hdeg]; decide)
  have hh := hv.orders h.tall (layer_border h.second (pow_ne_zero _ h.monic.ne_zero) 36)
    h.jn (by decide : (↑(61:ℕ):ℤ) = 27+36-2) h.equation w
  change (27:ℤ) ∣ 2*(F.rootMultiplicity w:ℤ) at hh
  have hy := (rootMultiplicity_pos hn).mpr hw'
  have ht' := order_le_degree F w
  exact ⟨w,show F.rootMultiplicity w = 27 by omega⟩

theorem Exterior.diagonal (h : Exterior P Q f J)
    (hz : (faceCol (dir 1 1) 81 P).rootMultiplicity z = 27) :
    ∃ c : K, Bound (dir 1 (-1)) (center c (slide z P)) 27 := by
  obtain ⟨p,hp,hh⟩ := h.arc (s := 1) (l := 2) (by decide) (by decide) rfl h.p hz
  have hd : X^2 ∣ C z+C (p.coeff 1)*X-p := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    interval_cases i
    · simp [coeff_zero_eq_eval_zero,hp]
    · simp
  have hu := shorten hh hd
  have hb := far_slide h.p z
  have hv : Bound (dir 1 1) (center (p.coeff 1) (slide z P)) 81 :=
    center_bound hb (by decide) _
  have hr : reindex (dir 1 1) 81 1 (center (p.coeff 1) (slide z P)) =
      translateY (C z+C (p.coeff 1)*X) (reindex (dir 1 1) 81 1 P) := by
    have hx := hb.reverse_shift (m := 0) (n := 1) (by decide) (p.coeff 1)
    simp only [shiftY,pow_zero,mul_one,pow_one,reverse_slide h.p] at hx
    rw [center,hx,center,subst_subst,subst_x,map_add,subst_y,subst_C,translateY,map_add,
      map_mul,along_X,along_C,along_C,add_assoc,add_comm (MvPolynomial.C _ * x K)]
  rw [Nat.cast_one,← hr] at hu
  have hw := hv.invert_level.reverse_slope (show Bound (inward 2 1)
    (reindex (dir 1 1) 81 1 (center (p.coeff 1) (slide z P))) (-54) from hu)
  rw [hv.invert_twice] at hw
  exact ⟨_,hw⟩

theorem Exterior.half (h : Exterior P Q f J) (hb : Bound (dir 2 1) P 81)
    (hz : (faceCol (dir 2 1) 81 P).rootMultiplicity z = 27) :
    Bound (inward 1 1) (center z (reindex (dir 2 1) 81 1 P)) (-27) := by
  obtain ⟨p,hp,hh⟩ := h.arc (s := 2) (l := 1) (by decide) (by decide) rfl hb hz
  have hd : X^1 ∣ C z-p := by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero]; simp [hp]
  have hu := shorten hh hd
  rw [translateY,along_C] at hu
  exact hu

end J2.TwentyFour396
