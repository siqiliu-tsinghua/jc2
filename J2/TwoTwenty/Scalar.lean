module

public import J2.TwoTwenty.Center

/-! # Reduction to a single scalar congruence at length 31 -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {K : Type*} [Field K] {r s : ℕ} {δ J : K}
  {f g F G H I U V b T : Polynomial K}

def horizontal (a : K) := C (3/13:K)+C a*X
def verticalPart (a : K) := 1+C (9*a/2)*X

structure Scalar (r : ℕ) (f : Polynomial K) (a c : K) (b T : Polynomial K) : Prop where
  origin : b.coeff 0 = -1
  first : X^5 ∣ action r (horizontal a) (verticalPart a) f+(r:Polynomial K)*b*f
  fourth : quartic c (b.coeff 1) (b.coeff 2) (b.coeff 3) (b.coeff 4) = 0
  degree : T.natDegree ≤ 23
  last : T.coeff 23 = 10*c
  variance : X^31 ∣ (r:Polynomial K)*f*operator r 5 0 f T +
    X^21*centered r c (horizontal a) (verticalPart a) f

variable [CharZero K]

theorem LocalFrame.coordinates (h : LocalFrame r s δ J f g F G H I) (hv : First r s δ f g F G U V) :
    U = horizontal (U.coeff 1) ∧ V = verticalPart (U.coeff 1)+C (δ/2)*X := by
  obtain ⟨hv₀,hu₀⟩ := h.leading hv
  have hv₁ : V.coeff 1 = 9*U.coeff 1/2+δ/2 := by linear_combination hv.v_one/6
  constructor
  · conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hv.du,hu₀]
    rw [horizontal,add_comm]
  · rw [eq_X_add_C_of_natDegree_le_one hv.dv,hv₀,hv₁,map_add,map_one C,verticalPart]
    ring

theorem Frame.coordinates (h : Frame r s δ J f g F G H I b) (hv : First r s δ f g F G U V) :
    U = horizontal (U.coeff 1) ∧ V = verticalPart (U.coeff 1)+C (δ/2)*X :=
  h.toLocalFrame.coordinates hv

theorem Frame.toScalar (h : Frame r s δ J f g F G H I b)
    (hv : First r s δ f g F G U V) (ht : T.natDegree ≤ 23)
    (hs : 5*X^21*remainder r δ U V f F H = operator r 5 0 f T) :
    Scalar r f (U.coeff 1) ((δ/2)^2) b (adjust (δ/2) U T) := by
  obtain ⟨hu,hv'⟩ := h.coordinates hv
  refine ⟨h.physical.origin,?_,h.physical.fourth,adjust_degree _ hv.du ht,
    adjust_last (h.last hv ht hs),?_⟩
  · rw [← hu,show action r U (verticalPart (U.coeff 1)) f+(r:Polynomial K)*b*f =
      F+(r:Polynomial K)*(b-C (δ/2)*X)*f by rw [hv.one,hv',action,action]; ring]
    exact h.physical.first
  · have he := hv.source
    rw [hv',show C δ = 2*C (δ/2) by
      rw [← map_ofNat C 2,← map_mul,mul_div_cancel₀ _ (by norm_num : (2:K) ≠ 0)]] at he
    have he' : 6*verticalPart (U.coeff 1) = GD.radial U+26*U := by linear_combination he
    rw [hv'] at hs
    rw [← hu,center_formula he' (hv' ▸ hv.one) hs]
    obtain ⟨p,hp⟩ := h.physical.variance
    exact ⟨25*p,by rw [hp]; ring⟩

theorem Frame.scalar (h : Frame r s δ J f g F G H I b) :
    ∃ a c T, Scalar r f a c b T := by
  obtain ⟨_,_,hn,hz⟩ := h.normalize
  obtain ⟨U,V,hv⟩ := hn.vector hz
  obtain ⟨T,ht,hs⟩ := hn.second_vector hv
  exact ⟨_,_,_,hn.toScalar hv ht hs⟩

theorem scalar_from_branch [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 55 r s 45 10 5 1 5 4 9) (hrs : r+s = 7) :
    ∃ (f g : Polynomial K) (J a c : K) (b T : Polynomial K),
      Pure r s f g J ∧ Scalar r f a c b T := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := from_branch h hrs
  obtain ⟨_,_,_,hc⟩ := hh.scalar
  exact ⟨_,_,_,_,_,_,_,hh.pure,hc⟩

end J2.TwoTwenty
