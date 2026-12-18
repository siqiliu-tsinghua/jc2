module

public import J2.Triple364.Parity

/-! # The three exceptional coefficients in the odd rows -/

@[expose] public section
noncomputable section
namespace J2.Triple364
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q U V H W : Plane K} {f R : Polynomial K}
    {e p n k a b i m j l r s c : ℕ} {J z u t B D L : K}
variable {g F G U₀ V₀ : K[X]} {a₀ b₀ c₀ d₀ v₀ : K}

def source (a b c d v : K) : Plane K :=
  x K^0*vertical (C a*X^4)+x K^10*vertical (C b*X^2)+x K^15*vertical (C c*X)+
  x K^20*vertical (C d)+x K^21*vertical (C v)

structure Frame (P Q : Plane K) (a b c d v : K) : Prop where
  left : Table P 5
  right : Table Q 7
  quad : (quadratic P).natDegree ≤ 4
  cube : (cubic P).natDegree ≤ 6
  head : a ≠ 0
  tail : v ≠ 0
  jac : localJac 10 14 P Q = source a b c d v

theorem frame [CharZero K] [IsAlgClosed K] (h : Branch P Q H z 52 5 7 39 13 13 4 13 9 3) :
    ∃ U V : Plane K, ∃ a b c d v : K, Frame U V a b c d v := by
  obtain ⟨A,B,hp,hq,a,b,c,d,v,ha,hv,hj⟩ := input h
  obtain ⟨u,hu,ht⟩ := hp.grid
  obtain ⟨w,hw,hs⟩ := hq.grid
  obtain ⟨hh,hi⟩ := hp.short ht
  refine ⟨_,_,_,u*w*b,u*w*c,u*w*d,_,ht,hs,hh,hi,mul_ne_zero (mul_ne_zero hu hw) ha,
    mul_ne_zero (mul_ne_zero hu hw) hv,?_⟩
  rw [lift5_jac hp hq hj]
  simp only [source,map_mul,map_pow,vertical_C,vertical_X,pow_zero]
  ring

theorem Table.shape (h : Table P e) {j m : ℕ} (hu : (coeffX P m).coeff j ≠ 0) :
    2*e ≤ m+5*j ∧ m+5*j ≤ 5*e := by
  rw [coeffX_coeff] at hu
  have := h.high _ (MvPolynomial.mem_support_iff.mpr hu)
  rw [wt_dir,idx_left,idx_right] at this
  exact ⟨le_of_not_gt fun hn => hu (h.low _ _ hn),by omega⟩

theorem Table.top (h : Table P e) : (border P).coeff e = 1 := by
  rw [← coeffX_zero,coeffX_coeff,← slice_coeff,h.monic.top,coeff_one_zero]

theorem Table.off (h : Table P e) {j m : ℕ}
    (ht : m+5*j < 2*e ∨ 5*e < m+5*j) : (coeffX P m).coeff j = 0 := by
  by_contra hn
  have := h.shape hn
  omega

theorem Frame.angle (h : Frame P Q a₀ b₀ c₀ d₀ v₀) :
    10*border P*derivative (border Q)-14*derivative (border P)*border Q = C a₀*X^4 := by
  have he := congrArg border h.jac
  rw [border_localJac] at he
  norm_num [source] at he
  linear_combination he

theorem Frame.square (h : Frame P Q a₀ b₀ c₀ d₀ v₀)
    (he : EvenTo m (coeffX P)) (ho : m%2 = 1) (hm : 4 < m) :
    5*(coeffX P m).coeff 3 - 4*(border P).coeff 4*(coeffX P m).coeff 4 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (h.quad.trans_lt hm)
  rw [quadratic,coeff_sub,coeff_ofNat_mul,coeff_ofNat_mul,pow_two,
    (he.slice 4).edge (he.slice 4) ho] at hz
  simp only [← coeffX_zero,coeffX_coeff,slice_coeff] at hz ⊢
  linear_combination hz

variable [CharZero K]

theorem Frame.ninth (h : Frame P Q a₀ b₀ c₀ d₀ v₀)
    (he : EvenTo 9 (coeffX P)) : (coeffX P 9).coeff 3 = 0 := by
  have hz := h.square he (by decide) (by decide)
  rw [h.left.off (m := 9) (j := 4) (by decide),mul_zero,sub_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

theorem Frame.fifteenth (h : Frame P Q a₀ b₀ c₀ d₀ v₀)
    (he : EvenTo 15 (coeffX P)) : (coeffX P 15).coeff 2 = 0 := by
  have hz := coeff_eq_zero_of_natDegree_lt (h.cube.trans_lt (by decide : 6 < 15))
  have hs := he.slice 4
  have ht := he.slice 3
  rw [cubic,coeff_add,coeff_sub,mul_assoc,coeff_ofNat_mul,coeff_ofNat_mul,coeff_ofNat_mul,
    pow_succ,pow_two,hs.edge ht (by decide),(hs.mul hs).edge hs (by decide),
    hs.edge hs (by decide)] at hz
  have hl : (slice P 4).coeff 15 = 0 := by
    rw [slice_coeff,← coeffX_coeff,h.left.off (by decide)]
  have hr : (slice P 3).coeff 15 = 0 := by
    rw [slice_coeff,← coeffX_coeff,h.left.off (by decide)]
  simp only [hl,hr,zero_mul,mul_zero,add_zero,sub_zero,slice_coeff,← coeffX_coeff] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end J2.Triple364
