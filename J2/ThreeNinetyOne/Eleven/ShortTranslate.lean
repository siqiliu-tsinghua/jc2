module

public import J2.ThreeNinetyOne.Eleven.ShortWindow

/-! # Separating the two parts of the translated product -/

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

variable {ε : K} {W : Polynomial (ResidueField O)} {N : K[X]} {β : K}

namespace Window

def before (v : K) (l w : K[X]) (i : ℕ) :=
  v⁻¹^i * ∑ j ∈ Finset.range 7, l.coeff j*w.coeff (7+i-j)

def after (v : K) (l w : K[X]) (i : ℕ) :=
  v⁻¹^i * ∑ j ∈ Finset.range (i+1), (l.coeff (7+j)-l.coeff j)*w.coeff (i-j)

theorem difference (he : Agree 55 h (l*w)) (hi : i < 7) :
    rear v h i - front v h i = before v l w i + after v l w i := by
  rw [rear,front,coeff_dilate,he.coeff (by omega : 7+i < 55),he.coeff (by omega : i < 55),
    coeff_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => l.coeff j*w.coeff k),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => l.coeff j*w.coeff k),
    show (7+i).succ=7+(i+1) by omega,Finset.sum_range_add]
  simp only [before,after,Nat.add_sub_add_left,sub_mul,Finset.sum_sub_distrib]
  ring

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
  (hb : Bands O (Good.dilate v⁻¹ w) β) (hs : Red O (d*7) 0)
include pr sol hs

theorem right (hi : i < 7) :
    Red O (d*(after v l w i - (l.coeff 7-1)*front v w i)) 0 := by
  have st := pr.stage
  have ht := st.roots
  have hl := sol.root st.split ht.l0 ht.left
  rw [after,Finset.sum_range_succ',Nat.sub_zero,Nat.add_zero,ht.l0,front,coeff_dilate,
    mul_add,show v⁻¹^i*((l.coeff 7-1)*w.coeff i) = (l.coeff 7-1)*(w.coeff i*v⁻¹^i) by ring,
    add_sub_cancel_right,Finset.mul_sum,Finset.mul_sum]
  apply Inner.sum_zero
  intro j hj
  have hc := Correction.copied hl ht.left st.split.degree (Nat.succ_pos j) (by omega)
  have hn := (hs.mul (pr.seven (by omega : j+1 < 21))).mul (ht.large.coeff (i-(j+1)))
  rw [zero_mul,zero_mul] at hn
  obtain ⟨u,hu,hq⟩ := hc.err
  obtain ⟨U,hU⟩ := Red.exists_of_mem hu
  have he : l.coeff (7+(j+1))-l.coeff (j+1) = 7*(7*u) := by
    field_simp at hq
    linear_combination hq
  rw [he,Stretch.root pr.nz w (i-(j+1))]
  convert hn.mul hU using 1
  · have hv := pr.nz
    rw [show v⁻¹^i = v⁻¹^(j+1)*v⁻¹^(i-(j+1)) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
    simp only [inv_pow]
    field_simp
  simp

include hb in
theorem left (hi : i < 7) :
    Red O (d*(before v l w i - w.coeff 7*front v w i)) 0 := by
  have st := pr.stage
  have ht := st.roots
  have hw := hb.first (by simp [coeff_dilate,ht.w0]) hi
  have he := (hb.coeff 1 i hi (by omega)).trans
    ((Cong7.refl (ht.large.coeff 7).mem).mul hw.symm)
  have h₀ : Red O (d*(v⁻¹^i*w.coeff (7+i)-w.coeff 7*front v w i)) 0 := by
    convert (he.scale hs).mul (st.vel.pow 7) using 1
    · have hn := pr.nz
      simp only [front,mul_one,coeff_dilate,pow_add,inv_pow]
      field_simp
    simp
  rw [before,show 7=6+1 from rfl,Finset.sum_range_succ',ht.l0,one_mul,Nat.sub_zero,
    mul_add,add_sub_assoc,mul_add]
  suffices ha : Red O (d*(v⁻¹^i*∑ j ∈ Finset.range 6,
      l.coeff (j+1)*w.coeff (7+i-(j+1)))) 0 by simpa using ha.add h₀
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Inner.sum_zero
  intro j hj
  have hl := sol.lift st.split ht.l0 ht.left (Nat.succ_pos j) (by omega)
  have ha := hl.scale hs
  rw [sub_zero] at ha
  have hh := ha.mul ((st.vel.pow (7-(j+1))).mul (ht.large.coeff (7+i-(j+1))))
  rw [zero_mul] at hh
  rw [Stretch.root pr.nz w (7+i-(j+1))]
  convert hh using 1
  rw [show v^(7+i-(j+1)) = v^i*v^(7-(j+1)) by rw [← pow_add]; congr 1; omega,inv_pow]
  have hn := pr.nz
  field_simp

end Window

end Short

end J2.ThreeNinetyOne.Eleven
