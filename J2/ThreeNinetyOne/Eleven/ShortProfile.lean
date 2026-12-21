module

public import J2.ThreeNinetyOne.Eleven.ShortCenter

/-! # The unique leading form at exponent seven -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Short

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Septic
local notation "L" => Good.linear

variable {δ : K} {P Q : Polynomial (ResidueField O)}
open Tangent

variable {x : ℕ → ResidueField O}

variable {ε : K} {W : Polynomial (ResidueField O)}


/-- At the common scale the left and right residues and the rescaled
integer seven no longer contain any unknown parameters. -/
structure Profile (O : ValuationSubring K) (f g h r t l w : K[X]) (v z c e : K)
    (H : Polynomial (ResidueField O)) : Prop where
  stage : Stage O f g h r t l w v z c e v⁻¹ (leftShape (ResidueField O)) (L 1^3) H 1
  nz : v ≠ 0
  gap : Red O ((v⁻¹)^2*z) 0
  root : Agree 7 H (L 1^2)
  early : Edge.Bound O r (v⁻¹^5) (fun _ => 0)
  later : Edge.Bound O r (v⁻¹^5*c) (fun _ => 0)

theorem Stage.profile [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (st : Stage O f g h r t l w v z c e δ P Q H D) :
    ∃ W, Profile O f g h r t l w v z c e W := by
  obtain ⟨R,A,hc,ha⟩ := st.frame.cubic st.source
  obtain ⟨B,sc⟩ := st.center hc
  obtain ⟨hb,hh⟩ := st.form sc hc
  have fr := st.renormalize hc ha sc
  have ht := st.roots
  have hp : Good.dilate B P = leftShape (ResidueField O) := by simpa [leftShape] using hh.small
  obtain ⟨x,y,s⟩ := st.fifth sc
  obtain ⟨hx,hy⟩ := s.terminal st sc hh.last
  refine ⟨Good.dilate B H,⟨st.source,st.split,fr,
    ⟨ht.left,ht.right,ht.product,ht.l0,ht.w0,ht.dw,sc.root st.frame.nz ht.large,
    by simp [coeff_dilate,ht.h0],?_⟩,one_ne_zero,st.vel,st.gap⟩,
    by simpa using sc.nz,sc.gap,hh.root,⟨?_⟩,⟨?_⟩⟩
  · simpa only [map_pow,hp] using agree_dilate ht.pow B
  · intro i hi
    exact hx _ hi ▸ s.first.scaled i hi
  intro i hi
  exact hy _ hi ▸ s.second.scaled i hi

theorem profile [CharZero K] [CharP (ResidueField O) 7] [IsAlgClosed K]
    (x : Lifted O f g h u v z F G H U V Z) (hf : F = L 1^7) :
    ∃ f g h r t l w v z c e W, Profile O f g h r t l w v z c e W := by
  obtain ⟨f,g,h,r,t,l,w,v,z,c,e,δ,P,Q,H,D,st⟩ := stage x hf
  obtain ⟨W,hw⟩ := st.profile
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw⟩

end Short

end J2.ThreeNinetyOne.Eleven
