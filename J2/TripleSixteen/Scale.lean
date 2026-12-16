module

public import J2.TripleSixteen.System
public import J2.Good.Blowup

/-! # Simultaneous change of scale for monic polynomials -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Good IsLocalRing GD.Triples

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}

def zoom (n : ℕ) (u : K) (p : K[X]) := C (u^n)*Good.dilate u⁻¹ p

theorem zoom_coeff (hu : u ≠ 0) {i : ℕ} (hi : i ≤ n) (p : K[X]) :
    (zoom n u p).coeff i = p.coeff i*u^(n-i) := by
  simpa only [zoom,one_mul,mul_one] using rescale_coeff hu hi p 1

theorem zoom_top (hu : u ≠ 0) (hm : A.Monic) (hd : A.natDegree = n) :
    (zoom n u A).coeff n = 1 := by
  rw [zoom_coeff hu le_rfl,Nat.sub_self,pow_zero,mul_one,← hd,coeff_natDegree,hm.leadingCoeff]

theorem zoom_le (u : K) (hd : A.natDegree = n) : (zoom n u A).natDegree ≤ n :=
  (natDegree_C_mul_le ..).trans ((dilate_degree ..).trans hd.le)

theorem monic_degree {A : K[X]} (ht : A.coeff n = 1) (hd : A.natDegree ≤ n) :
    A.Monic ∧ A.natDegree = n := by
  have h := le_antisymm hd (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  exact ⟨by rw [Monic,← coeff_natDegree,h,ht],h⟩

theorem zoom_monic (hu : u ≠ 0) (hm : A.Monic) (hd : A.natDegree = n) :
    (zoom n u A).Monic ∧ (zoom n u A).natDegree = n :=
  monic_degree (zoom_top hu hm hd) (zoom_le u hd)

/-- Use all the strictly lower coefficients as weighted projective
coordinates. A single change of scale keeps all leading terms and at
least one of the lower coefficients in the special fibre. -/
theorem project [IsAlgClosed K] (R : ValuationSubring K) {ι : Type*} [Fintype ι]
    (f : ι → K[X]) (hm : ∀ i, (f i).Monic) (hne : ∃ i, f i ≠ X^(f i).natDegree) :
    ∃ (u : K) (F : ι → Polynomial (ResidueField R)), u ≠ 0 ∧
      (∀ i, RedPoly R (zoom (f i).natDegree u (f i)) (F i)) ∧ ∃ i, F i ≠ X^(F i).natDegree := by
  let I := Σ i, Fin (f i).natDegree
  let v (j : I) := (f j.1).coeff j.2.val
  let w (j : I) := (f j.1).natDegree-j.2.val
  have hv : ∃ j, v j ≠ 0 := by
    obtain ⟨i,hi⟩ := hne
    by_contra! hz
    apply hi
    ext k
    rw [coeff_X_pow]
    rcases lt_trichotomy k (f i).natDegree with h|rfl|h
    · rw [ite_eq_right (by omega)]
      exact hz ⟨i,⟨k,h⟩⟩
    · simp [coeff_natDegree,(hm i).leadingCoeff]
    rw [ite_eq_right (by omega),coeff_eq_zero_of_natDegree_lt h]
  obtain ⟨u,hu,hg,⟨i,j⟩,hj⟩ := weighted R v w (fun j => Nat.sub_pos_of_lt j.2.isLt) hv
  have hf (a : ι) : ∃ F, RedPoly R (zoom (f a).natDegree u (f a)) F := by
    apply RedPoly.of_integral
    intro k
    rcases lt_trichotomy k (f a).natDegree with h|rfl|h
    · rw [zoom_coeff hu h.le]
      exact hg ⟨a,⟨k,h⟩⟩
    · rw [zoom_top hu (hm _) rfl]
      exact R.one_mem
    rw [coeff_eq_zero_of_natDegree_lt ((zoom_le u rfl).trans_lt h)]
    exact R.zero_mem
  choose F hF using hf
  refine ⟨u,F,hu,hF,i,?_⟩
  have hd := (monic_degree (((hF i).coeff _).eq (Red.one R) (zoom_top hu (hm i) rfl))
    ((hF i).degree (zoom_le u rfl))).2
  have hs : (F i).coeff j.val = 1 := by
    apply ((hF i).coeff _).eq (Red.one R)
    rw [zoom_coeff hu j.isLt.le]
    exact hj
  intro he
  rw [hd] at he
  rw [he,coeff_X_pow,ite_eq_right (by have := j.isLt; omega)] at hs
  exact zero_ne_one hs

theorem System.zoomed (s : System n h l d A H L D) (hu : u ≠ 0) (hd : n+d = 3*l+1) :
    System n h l d (zoom n u A) (zoom h u H) (zoom l u L) (zoom d u D) := by
  obtain ⟨ma,da⟩ := zoom_monic hu s.ma s.da
  obtain ⟨mh,dh⟩ := zoom_monic hu s.mh s.dh
  obtain ⟨ml,dl⟩ := zoom_monic hu s.ml s.dl
  obtain ⟨md,dd⟩ := zoom_monic hu s.md s.dd
  refine ⟨ma,mh,ml,md,da,dh,dl,dd,?_,?_,?_,?_⟩
  · intro hn
    rw [zoom_coeff hu (by omega),s.ca hn,zero_mul]
  · intro hn
    rw [zoom_coeff hu (Nat.zero_le _),s.ch hn,zero_mul]
  · obtain ⟨c,hc⟩ := s.clock
    refine ⟨u^n*u^h*u^l*u⁻¹*c,?_⟩
    unfold Relation at hc ⊢
    have he := congrArg (Good.dilate u⁻¹) hc
    simp only [map_mul,map_sub,map_ofNat,dilate_C] at he
    simp only [zoom,derivative_C_mul,derivative_dilate,map_mul]
    linear_combination C (u^n)*C (u^h)*C (u^l)*C u⁻¹*he
  have he := congrArg (Good.dilate u⁻¹) s.extra
  simp only [map_mul,map_sub,map_ofNat,map_pow,map_neg] at he
  have hp : (C (u^l) : K[X])^3 = C (u^n)*C (u^d)*C u⁻¹ := by
    rw [← map_mul,← map_mul,← pow_add,hd,pow_succ u,mul_inv_cancel_right₀ hu,
      Nat.mul_comm 3 l,pow_mul,← map_pow]
  simp only [zoom,derivative_C_mul,derivative_dilate,mul_pow,hp]
  linear_combination C (u^n)*C (u^d)*C u⁻¹*he

theorem equation_scale (b J : K) (B : K[X]) :
    equation (b*J) (C b*B) = C b^2*equation J B := by
  rw [equation,equation,map_mul]
  ring

theorem Signed.zoomed (s : Signed A H T J) (u : K) (n h : ℕ) :
    Signed (zoom n u A) (zoom h u H) (Good.dilate u⁻¹ T) (u^n*u⁻¹*(u^h)^2*J) := by
  let b := u^n*u⁻¹*(u^h)^2
  have hB : color (zoom n u A) (zoom h u H) (Good.dilate u⁻¹ T) =
      C b * Good.dilate u⁻¹ (color A H T) := by
    simp only [color,b,zoom,derivative_C_mul,derivative_dilate]
    simp only [map_mul,map_pow]
    ring
  unfold Signed
  rw [hB,equation_scale]
  have he : equation J (Good.dilate u⁻¹ (color A H T)) =
      Good.dilate u⁻¹ (equation J (color A H T)) := by
    simp only [equation,map_add,map_mul,map_pow,map_ofNat,dilate_C]
  rw [he,map_mul C,map_mul C]
  exact mul_dvd_mul (dvd_pow (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_refl _) _) _) (by decide : (2:ℕ) ≠ 0))
    (map_dvd (Good.dilate u⁻¹) s)

end J2.TripleSixteen
