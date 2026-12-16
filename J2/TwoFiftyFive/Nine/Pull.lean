module

public import J2.TwoFiftyFive.Nine.Exchange
public import J2.TwoTen.Ten.Boundary

/-! # Returning to the conjugate poles from infinity in the exchanged variable -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open MvPolynomial Residue

variable {K : Type*} [Field K] {P Q R T U : Plane K} {f g D : Polynomial K} {a J : K}
    {e i j m n : ℕ}
open TwoHundred.Seven (light)
open TwoTen.Ten (cross)

abbrev w := dir (-1) 1
def delta (D : Polynomial K) := 1 + C (D.coeff 1)*x K + C (D.coeff 0)*x K^2
def lift (D : Polynomial K) := subst (x K) (y K^2*delta D)
def pull := subst (x K*y K) (y K)

theorem form (hm : D.Monic) (hd : D.natDegree = 2) :
    D = Polynomial.X^2 + Polynomial.C (D.coeff 1)*Polynomial.X + Polynomial.C (D.coeff 0) := by
  have hh := D.as_sum_range_C_mul_X_pow
  have ht : D.coeff 2 = 1 := hd ▸ hm.coeff_natDegree
  rw [hd] at hh
  norm_num [Finset.sum_range_succ,ht] at hh
  linear_combination hh

theorem vertical_w (hd : D.natDegree = 2) : Bound w (vertical D) 2 := by
  intro m hm
  have hv : entry (vertical D) (m 0) (m 1) ≠ 0 := by
    rw [entry,idx_eta]; exact mem_support_iff.mp hm
  rw [← coeffX_coeff,coeffX_vertical] at hv
  split at hv
  · have := Polynomial.le_natDegree_of_ne_zero hv
    rw [wt_dir]; omega
  simp at hv

theorem flip_D (hm : D.Monic) (hd : D.natDegree = 2) :
    reindex w 2 0 (vertical D) = delta D := by
  have hy : Bound w (y K) 1 := bound_y _ _
  have he : reindex w 1 0 (y K) = 1 := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    norm_num [w,wt_dir]
  have ht : reindex w 2 0 (y K^2) = 1 := by
    rw [show (2:ℤ) = ↑(2:ℕ)*1 by decide,hy.reindex_pow,he,one_pow]
  have hi : reindex w 2 0 (y K) = x K := by
    rw [hy.reindex_raise (by decide : (1:ℤ) ≤ 2),he]; norm_num
  conv_lhs => rw [form hm hd]
  simp only [map_add,map_mul,map_pow,vertical_X,vertical_C,ht,reindex_C_mul,hi,reindex_C]
  norm_num [delta]

theorem flip_x : reindex w (-1) 0 (x K) = y K := by
  rw [show x K = monomial (idx 1 0) 1 by simp [monomial_pair],reindex_term]
  norm_num [wt_dir,w]

theorem flip_scale (hm : D.Monic) (hd : D.natDegree = 2)
    (h : Bound (axis 1) T m) :
    reindex w m 0 (Exchange.scale 2 D T) = lift D (cross m T) := by
  have hx : Bound w (x K) (-1) := bound_x _ _
  have hl : Bound w (x K^2*vertical D) 0 := (hx.pow 2).mul (vertical_w hd)
  have hr : Bound w (y K) 1 := bound_y _ _
  have he : reindex w 1 0 (y K) = 1 := by
    rw [show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    norm_num [w,wt_dir]
  have hf : reindex w 0 0 (x K^2*vertical D) = y K^2*delta D := by
    change reindex w (↑(2:ℕ)*(-1)+2) _ _ = _
    rw [(hx.pow 2).reindex_mul (vertical_w hd),hx.reindex_pow,flip_x,flip_D hm hd]
  rw [T.as_sum,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d hd'
  rw [Exchange.scale,reindex_subst_term (v := axis 1) hl hr (h _ hd'),TwoTen.Ten.cross,reindex_term]
  simp only [show axis 1 0 = 0 by decide,axis_self,lift,hf,he,one_pow,mul_one,
    map_mul,map_pow,subst_C,subst_x,subst_y]

theorem flip_pull (P : Plane K) :
    reindex w 0 0 (subst (x K) (x K*y K) P) = pull P := by
  have hx : Bound w (x K) (-1) := bound_x _ _
  have hx' := hx.mono (show (-1:ℤ) ≤ 0 by decide)
  have hy : Bound w (y K) 1 := bound_y _ _
  have hz : Bound w (x K*y K) 0 := hx.mul hy
  have he : reindex w 0 0 (x K) = x K*y K := by
    rw [hx.reindex_raise (by decide : (-1:ℤ) ≤ 0),flip_x]; norm_num
  have hf : reindex w 0 0 (x K*y K) = y K := by
    change reindex w (-1+1) _ _ = _
    rw [hx.reindex_mul hy,flip_x,
      show y K = monomial (idx 0 1) 1 by simp [monomial_pair],reindex_term]
    norm_num [w,wt_dir,monomial_pair]
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [reindex_subst_term (v := dir 0 0) hx' hz (by simp [wt_dir]),monomial_pair]
  simp only [dir_zero,dir_one,he,hf,wt_dir,mul_zero,add_zero,sub_zero,
    Int.toNat_zero,pow_zero,one_mul,pull,map_mul,map_pow,subst_C,subst_x,subst_y]

theorem Frame.light_bound (h : Frame e P a D) : Bound w (light e P) e := by
  intro d hd
  have := h.bounds hd
  rw [wt_dir]
  omega

theorem Frame.flip_light (h : Frame e P a D) :
    y K^e * reindex w e 0 (light e P) = pull P := by
  have hx : Bound w (x K) (-1) := bound_x _ _
  have ht := (hx.pow e).reindex_mul h.light_bound 0
  rw [h.clear,show (e:ℤ)*(-1)+e = 0 by ring,hx.reindex_pow,flip_x,flip_pull] at ht
  exact ht.symm

theorem ExchangeData.pull_eq (h : ExchangeData e P T a D) :
    y K^e*lift D (cross (↑(5*e:ℕ)) T) = delta D^(2*e)*pull P := by
  rw [← flip_scale h.dm h.dd h.box.right,h.eqn,
    show (↑(5*e:ℕ):ℤ) = ↑(2*e:ℕ)*2+e by omega,
    ((vertical_w h.dd).pow _).reindex_mul h.light_bound,(vertical_w h.dd).reindex_pow,
    flip_D h.dm h.dd,← h.flip_light]
  ring

/-- Only the two heavy places and the simple remaining roots enter
the quotient calculation. The polynomial may have higher vertical
degree away from the border. -/
structure OrbitData (P Q : Plane K) (f : Polynomial K) (a J : K) : Prop extends
    Poles.Face 2 3 5 3 25 P Q f J where
  nz : a ≠ 0
  plus : f.rootMultiplicity a = 9
  minus : f.rootMultiplicity (-a) = 9
  light : ∀ t : K, t ≠ a → t ≠ -a → f.rootMultiplicity t ≤ 1

theorem Column.orbitData (h : Column P Q R f a J) : OrbitData P Q f a J :=
  ⟨h.toData.toFace,h.nz,h.plus,h.minus,h.light⟩

/-- Data common to the rectangular and sloping versions of the
quadratic exchange. -/
structure ExchangeRows (e : ℕ) (P T : Plane K) (a : K) (D : Polynomial K) : Prop where
  nz : a ≠ 0
  dm : D.Monic
  dd : D.natDegree = 2
  heavy : Bound (inward 1 2) (center a P) (-↑(9*e:ℕ))
  height : Bound (axis 1) T (↑(5*e:ℕ))
  pull_eq : y K^e*lift D (cross (↑(5*e:ℕ)) T) = delta D^(2*e)*pull P

theorem ExchangeData.core (h : ExchangeData e P T a D) : ExchangeRows e P T a D :=
  ⟨h.nz,h.dm,h.dd,h.heavy,h.box.right,h.pull_eq⟩

@[simp] theorem border_delta (D : Polynomial K) : border (delta D) = 1 := by
  simp [delta]

@[simp] theorem border_lift (D : Polynomial K) (P : Plane K) :
    border (lift D P) = (border P).comp (Polynomial.X^2) := by
  simp [lift,border_subst]

@[simp] theorem border_pull (P : Plane K) : border (pull P) = border P := by
  rw [P.as_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [monomial_pair,pull]
  simp

end J2.TwoFiftyFive.Nine
