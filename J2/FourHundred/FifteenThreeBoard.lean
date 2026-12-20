module

public import J2.FourHundred.FifteenThreeTransfer

/-! # The common sextic and decic system with a quartic source -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

structure Board (P Q : Plane K) (g σ : K[X]) (J : K) : Prop where
  first : MonicY P 6
  second : MonicY Q 10
  small : Bound (dir 5 4) P 24
  large : Bound (dir 5 4) Q 40
  degree : σ.natDegree = 3
  nonzero : J ≠ 0
  equation : localJac 3 5 P Q = MvPolynomial.C J*quartic g (y K+along σ)

theorem move_monic (h : MonicY P n) (f : K[X]) : MonicY (translateY f P) n :=
  ⟨h.bound.translateY f,(h.bound.translateY_top f).trans h.top⟩

theorem move_source (h : localJac 3 5 P Q = MvPolynomial.C J*quartic g (y K+along f))
    (L : K[X]) : localJac 3 5 (translateY L P) (translateY L Q) =
      MvPolynomial.C J*quartic g (y K+along (L+f)) := by
  rw [translateY,localJac_subst_y,h]
  have ht : MvPolynomial.pderiv 1 (y K+along L) = 1 := by simp [along_dy,y]
  simp only [ht,mul_one,quartic,map_add,map_mul,map_pow,subst_y,subst_x,subst_C,
    subst_along,add_assoc]

theorem displacement_degree (ha : a ≠ 0) (b c : K) :
    (displacement a b c).natDegree = 3 := by
  have hu : (displacement a b c).natDegree ≤ 3 := by
    unfold displacement
    compute_degree
  apply le_antisymm hu
  apply le_natDegree_of_ne_zero
  simp [displacement,coeff_C_mul,coeff_X_pow,ha]

theorem Frame.board [CharZero K] (h : Frame P Q f L J) :
    ∃ U V g σ κ, Board (K:=K) U V g σ κ := by
  obtain ⟨g,p,hg⟩ := inverse_exists h.nz
  obtain ⟨R,hr⟩ := h.first.reverse hg
  obtain ⟨S,hs⟩ := h.second.reverse hg
  obtain ⟨u,v,κ,hκ,hp,hq,hj⟩ := h.exchange_pair hg hr hs
  obtain ⟨a,b,c,W,hw⟩ := outer_shift h.nw g
  have hd := displacement_degree hw.nz b c
  refine ⟨_,_,g,displacement a b c,κ,move_monic hp (displacement a b c),
    move_monic hq (displacement a b c),?_,?_,hd,hκ,?_⟩
  · rw [translateY,map_mul,subst_C]
    exact (h.first.transferred hr hg hw).C_mul u
  · rw [translateY,map_mul,subst_C]
    exact (h.second.transferred hs hg hw).C_mul v
  · have hv := move_source (f:=0) (by simpa using hj :
        localJac 3 5 (MvPolynomial.C u*exchange 3 R) (MvPolynomial.C v*exchange 5 S) =
          MvPolynomial.C κ*quartic g (y K+along 0)) (displacement a b c)
    simpa using hv

theorem line_degree {d : ℤ} (h : Bound (dir 5 4) P d)
    (he : d < (↑n+1)*5+↑j*4) : (slice P j).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [slice_coeff]
  by_contra hn
  have hv := h _ (MvPolynomial.mem_support_iff.mpr hn)
  rw [wt_dir,idx_left,idx_right] at hv
  omega

theorem constant_move {d : ℤ} (h : Bound (dir 5 4) P d) (a : K) :
    Bound (dir 5 4) (translateY (C a) P) d := by
  rw [translateY,along_C]
  exact h.subst (bound_x _ _) ((bound_y _ _).add ((bound_C _ _).mono (by decide)))

theorem Board.move (h : Board P Q g f J) (a : K) :
    Board (translateY (C a) P) (translateY (C a) Q) g (C a+f) J := by
  refine ⟨move_monic h.first _,move_monic h.second _,constant_move h.small _,
    constant_move h.large _,?_,h.nonzero,move_source h.equation _⟩
  rw [natDegree_add_eq_right_of_natDegree_lt (by simp [h.degree]),h.degree]

theorem Board.depress [CharZero K] (h : Board P Q g f J) :
    ∃ U V L, Board U V g L J ∧ slice U 5 = 0 := by
  have hd := line_degree h.small (n:=0) (j:=5) (by decide)
  let a := (slice P 5).coeff 0/6
  refine ⟨_,_,_,h.move (-a),?_⟩
  have he := h.first.bound.slice_moveY_next (m:=5) h.first.top (C a)
  rw [translateY,map_neg,map_neg,along_C,← sub_eq_add_neg]
  rw [moveY,along_C] at he
  rw [he,show slice P 5 = C ((slice P 5).coeff 0) from
    eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)]
  dsimp only [a]
  norm_num
  rw [sub_eq_zero,← show C (6:K) = 6 by rw [map_ofNat],← map_mul,
    mul_div_cancel₀ _ (by norm_num : (6:K) ≠ 0)]

theorem board [CharZero K] [IsAlgClosed K]
    (h : Routed P Q H z 3 5 60 20 60 20 4 1 20 3 15 ⟨60,20,[]⟩) :
    ∃ U V g σ κ, Board (K:=K) U V g σ κ ∧ slice U 5 = 0 := by
  obtain ⟨A,B,d,w,J,hf⟩ := frame h
  obtain ⟨R,S,g,f,κ,hb⟩ := hf.board
  obtain ⟨U,V,L,hv,h₅⟩ := hb.depress
  exact ⟨U,V,g,L,κ,hv,h₅⟩

end J2.FourHundred.FifteenThree
