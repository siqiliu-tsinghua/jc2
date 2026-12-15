module

public import J2.ElevenFive.Fourth
public import J2.GD.Terminal

/-! # A nonzero fourth-order residue for the elevenfold terminal -/

@[expose] public section
noncomputable section
namespace J2.ElevenFive
open Polynomial GD Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  {f g l A B R : Polynomial K} {J u : K}

theorem Pure.fourth (h : Pure f g J) (hl : Jet 1 3 5 f l) : l.coeff 4 ≠ 0 := by
  obtain ⟨V,hV⟩ := over_prime K (by decide : Nat.Prime 29)
  let E := AlgebraicClosure (ResidueField V)
  let ι := algebraMap (ResidueField V) E
  let φ := ι.comp (residue V)
  obtain ⟨d,F,G,L,_,hF,_,hs⟩ := h.reduce φ
  obtain ⟨a,t,ha,hm⟩ := hs.classify
  obtain ⟨T,hT,ht⟩ := hm.fourth
  have hu : IsUnit ((3:ℕ):V) := by
    rw [← residue_ne_zero_iff_isUnit,map_natCast]
    exact natCast_nonzero (p := 29) (by decide) (by decide)
  obtain ⟨b,hb⟩ := hu.exists_right_inv
  have hj : Jet 1 3 5 (F.map V.subtype) (Good.dilate d l) := by
    rw [hF]
    exact jet_dilate hl d
  have hk := jet_dilate hT a⁻¹
  have hz : Good.dilate a⁻¹ (Good.dilate a (F.map φ)) = F.map φ := by
    ext i
    rw [coeff_dilate,coeff_dilate,mul_assoc,← mul_pow,mul_inv_cancel₀ ha,one_pow,mul_one]
  rw [hz] at hk
  have h₁ := approx_coeff V.subtype F hb hj 4 (by decide)
  have h₂ := approx_coeff φ F hb hk 4 (by decide)
  intro he
  rw [coeff_dilate,he,zero_mul] at h₁
  rw [coeff_dilate,show (approx 1 3 b F 5).coeff 4 = 0 from Subtype.ext h₁,map_zero] at h₂
  exact mul_ne_zero ht (pow_ne_zero _ (inv_ne_zero ha)) h₂.symm

theorem cubic (h : Terminal 3 5 11 3 29 A B f g u J)
    (hd : R.degree < 99) (hr : R.coeff 98 = 0) (hv : A^3 ∣ B^2-R) : False := by
  obtain ⟨a,ha,he⟩ := h.bracket
  have h₁ := h.small.low
  have h₂ := h.large.low
  have hu := theta_le 5 3 f g
  rw [he,natDegree_C_mul ha,natDegree_X_pow] at hu
  have hp : Pure f g a := ⟨h.small.base,h.large.base,by omega,by omega,ha,he⟩
  obtain ⟨l,hl⟩ := jet_exists (f := f) 1 5 (by decide : 0 < 3) h.jet.base
  exact hp.fourth hl (h.missing (w := 0) (p := 2) (j := 3) (d := 4)
    (by decide) (by decide) (by decide) rfl rfl hd hr (by simpa using hv) hl)

end J2.ElevenFive
