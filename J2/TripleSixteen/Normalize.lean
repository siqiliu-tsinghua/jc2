module

public import J2.TripleSixteen.Scale
public import J2.Good.Family

/-! # Specializing the clock and the signed angular equation together -/

@[expose] public section
noncomputable section
namespace J2.TripleSixteen
open Polynomial Good IsLocalRing GD.Triples

variable {K : Type*} [Field K] {A H L D T : K[X]} {J c b u : K} {n h l d t : ℕ}
variable {R : ValuationSubring K} {a e p q B : Polynomial (ResidueField R)}

theorem transfer (ha : RedPoly R A a) (hm : A.Monic) (hd : A.natDegree = n) :
    a.Monic ∧ a.natDegree = n :=
  monic_degree ((ha.coeff _).eq (Red.one R) (by rw [← hd,coeff_natDegree,hm.leadingCoeff]))
    (ha.degree hd.le)

theorem System.transfer (s : System n h l d A H L D)
    (ha : RedPoly R A a) (hh : RedPoly R H e) (hl : RedPoly R L p) (hd : RedPoly R D q) :
    System n h l d a e p q := by
  obtain ⟨ma,da⟩ := TripleSixteen.transfer ha s.ma s.da
  obtain ⟨mh,dh⟩ := TripleSixteen.transfer hh s.mh s.dh
  obtain ⟨ml,dl⟩ := TripleSixteen.transfer hl s.ml s.dl
  obtain ⟨md,dd⟩ := TripleSixteen.transfer hd s.md s.dd
  refine ⟨ma,mh,ml,md,da,dh,dl,dd,fun h => (ha.coeff _).of_eq_zero (s.ca h),
    fun h => (hh.coeff _).of_eq_zero (s.ch h),?_,?_⟩
  · obtain ⟨c,hc⟩ := s.clock
    have ht := (((((RedPoly.ofNat R 5).mul ha.deriv).mul hh).mul hl).sub
      ((ha.mul hh.deriv).mul hl)).sub ((((RedPoly.ofNat R 4).mul ha).mul hh).mul hl.deriv)
    unfold Relation at hc
    rw [hc] at ht
    exact ⟨_,ht.of_const.2⟩
  exact ((ha.mul hd.deriv).sub (((RedPoly.ofNat R 5).mul ha.deriv).mul hd)).eq
    ((RedPoly.ofNat R 11).neg.mul (hl.pow 3)) s.extra

theorem Signed.mul (s : Signed A H T J) (u : K) :
    Signed A H (C u*T) (u^5*J) := by
  unfold Signed
  rw [show color A H (C u*T) = C (u^5)*color A H T by
    rw [color,color,mul_pow,map_pow]; ring,equation_scale]
  exact dvd_mul_of_dvd_right s _

theorem Signed.transfer (s : Signed A H T J) (hm : A.Monic) (ha : RedPoly R A a)
    (hh : RedPoly R H e) (ht : RedPoly R T B) {j : ResidueField R} (hj : Red R J j) :
    Signed a e B j := by
  have hc := (ha.deriv.mul (hh.pow 2)).mul (ht.pow 5)
  exact ha.dvd ((((RedPoly.ofNat R 3).mul (hj.const.pow 2)).add
    (((RedPoly.ofNat R 60).mul hj.const).mul hc)).add
    ((RedPoly.ofNat R 100).mul (hc.pow 2))) hm s

theorem Signed.nonzero [CharP K 37] (s : Signed A H T J)
    (h : 0 < A.natDegree) (hs : T ≠ 0 ∨ J ≠ 0) : T ≠ 0 := by
  intro ht
  obtain hj := hs.resolve_left (not_not.mpr ht)
  have hn : (3:K) ≠ 0 := by
    simpa using (CharP.cast_eq_zero_iff K 37 3).not.mpr (by decide)
  have hd : A ∣ C (3*J^2) := by
    simpa [Signed,equation,color,ht,map_ofNat] using s
  have hl := natDegree_le_of_dvd hd (C_ne_zero.mpr (mul_ne_zero hn (pow_ne_zero 2 hj)))
  rw [natDegree_C] at hl
  exact h.not_ge hl

theorem Signed.reduce [IsAlgClosed K] [CharP (ResidueField R) 37]
    (s : Signed A H T J) (hm : A.Monic) (ha : RedPoly R A a) (hh : RedPoly R H e)
    (ht : T ≠ 0) (hd : T.natDegree+3 < n) (da : a.natDegree = n) :
    ∃ (B : Polynomial (ResidueField R)) (j : ResidueField R), B.Monic ∧
      B.natDegree+3 < n ∧ Signed a e B j := by
  obtain ⟨u,F,_,hf,i,hi⟩ := weighted_family R (fun i : Bool => if i then C J else T)
    (fun i => if i then 5 else 1) (by decide) ⟨false,ht⟩
  have hT : RedPoly R (C u*T) (F false) := by simpa using hf false
  have hJ : RedPoly R (C (u^5*J)) (F true) := by simpa using hf true
  obtain ⟨hj,hj'⟩ := hJ.of_const
  have hs := (s.mul u).transfer hm ha hh hT hj
  have hn := hs.nonzero (by omega) (by
    cases i
    · exact Or.inl hi
    right
    intro hz
    exact hi (hj'.trans (by rw [hz,map_zero])))
  have hb := hT.degree (natDegree_C_mul_le u T)
  refine ⟨_,_,?_,?_,hs.mul (F false).leadingCoeff⁻¹⟩
  · rw [Monic,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn)]
  have := natDegree_C_mul_le (F false).leadingCoeff⁻¹ (F false)
  omega

theorem Model.reduce [CharZero K] [IsAlgClosed K] (s : Model n A H L T c J) :
    ∃ R : ValuationSubring K, CharP (ResidueField R) 37 ∧
      ∃ (a e p q B : Polynomial (ResidueField R)) (j : ResidueField R),
        System n (16-3*n) (2*n-4) (5*n-11) a e p q ∧ Visible a e p q ∧
          B.Monic ∧ B.natDegree+3 < n ∧ Signed a e B j := by
  obtain ⟨R,hR⟩ := over_prime K (by decide : Nat.Prime 37)
  obtain ⟨A,H,L,D,T,sys,hv,ht,hd,hs⟩ := s.setup
  let f : Fin 4 → K[X] := ![A,H,L,D]
  have hm : ∀ i, (f i).Monic := by
    intro i
    fin_cases i
    · exact sys.ma
    · exact sys.mh
    · exact sys.ml
    · exact sys.md
  have hne : ∃ i, f i ≠ X^(f i).natDegree := by
    rcases hv with ha|hh|hl|hd
    · exact ⟨0,ha⟩
    · exact ⟨1,hh⟩
    · exact ⟨2,hl⟩
    · exact ⟨3,hd⟩
  obtain ⟨u,F,hu,hf,i,hi⟩ := project R f hm hne
  have ha : RedPoly R (zoom A.natDegree u A) (F 0) := hf 0
  have hh : RedPoly R (zoom H.natDegree u H) (F 1) := hf 1
  have hl : RedPoly R (zoom L.natDegree u L) (F 2) := hf 2
  have hD : RedPoly R (zoom D.natDegree u D) (F 3) := hf 3
  rw [sys.da] at ha
  rw [sys.dh] at hh
  rw [sys.dl] at hl
  rw [sys.dd] at hD
  have hz := sys.zoomed hu (by omega)
  have hr := hz.transfer ha hh hl hD
  have hn : Good.dilate u⁻¹ T ≠ 0 := by
    intro he
    have := congrArg (fun p : K[X] => p.coeff T.natDegree) he
    rw [coeff_dilate,coeff_natDegree,coeff_zero] at this
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr ht) (pow_ne_zero _ (inv_ne_zero hu)) this
  obtain ⟨B,j,hb⟩ := (hs.zoomed u _ _).reduce hz.ma ha hh hn
    (by have := dilate_degree T u⁻¹; omega) hr.da
  refine ⟨R,hR,_,_,_,_,B,j,hr,?_,hb⟩
  unfold Visible
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr hi))

end J2.TripleSixteen
