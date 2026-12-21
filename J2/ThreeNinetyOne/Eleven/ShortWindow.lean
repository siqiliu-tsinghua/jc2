module

public import J2.ThreeNinetyOne.Eleven.ShortCorrection

/-! # The first coefficients after division by the powers of the velocity -/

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

abbrev front (v : K) (f : K[X]) := (Good.dilate v⁻¹ f).coeff

def rear (v : K) (f : K[X]) (i : ℕ) := v⁻¹^i*f.coeff (7+i)

def base (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0

theorem invert (hv : v ≠ 0) : v⁻¹^i*(v^i*a) = a := by
  rw [inv_pow,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hv),one_mul]

theorem congr_red [CharP (ResidueField O) 7] (hs : Cong7 O a b) (hb : Red O b A) :
    Red O a A := by
  obtain ⟨x,hx,he⟩ := hs.err
  obtain ⟨X,hX⟩ := Red.exists_of_mem hx
  rw [he]
  simpa [show (7:ResidueField O)=0 from CharP.cast_eq_zero _ 7] using
    hb.add ((Red.ofNat O 7).mul hX)

theorem Bands.first (hb : Bands O w β) (hw : w.coeff 0 = 1) (hi : i < 7) :
    Cong7 O (w.coeff i) (band β i) := by
  simpa only [mul_zero,zero_add,hw,one_mul] using hb.coeff 0 i hi (by omega)

theorem Bands.head [CharP (ResidueField O) 7] (hb : Bands O w β) (hw : w.coeff 0 = 1)
    (hi : i < 7) : Red O (w.coeff i) (base i) := by
  apply congr_red (hb.first hw hi)
  unfold band base
  split_ifs
  · simpa using Red.one O
  · simpa using (Red.ofNat O 2).mul hb.root
  · simpa using hb.root.pow 2
  simpa using Red.zero O

variable [CharZero K] [CharP (ResidueField O) 7]
  (pr : Profile O f g h r t l w v z c e W) (sol : Solid O r c)
include pr sol

theorem outer_front (hi : i < 7) : Red O (front v l i) ((1:Polynomial (ResidueField O)).coeff i) := by
  have ht := pr.stage.roots
  rw [front,coeff_dilate,coeff_one]
  by_cases hj : i = 0
  · simpa [hj,ht.l0] using Red.one O
  rw [ite_eq_right hj]
  have hh := sol.lift pr.stage.split ht.l0 ht.left (by omega : 0 < i) hi
  obtain ⟨x,hx,he⟩ := hh.err
  obtain ⟨X,hX⟩ := Red.exists_of_mem hx
  rw [he,zero_add]
  simpa only [zero_mul,mul_zero,mul_comm,mul_assoc,mul_left_comm] using (pr.seven (by omega : i < 21)).mul hX

theorem front_red (hb : Bands O (Good.dilate v⁻¹ w) β) (hi : i < 7) :
    Red O (front v h i) (base i) := by
  have ht := pr.stage.roots
  have hl : Match (Red O) 7 (front v l) (1:Polynomial (ResidueField O)).coeff :=
    fun _ hj => outer_front pr sol hj
  have hw : Match (Red O) 7 (front v w) W.coeff := fun j _ => ht.large.coeff j
  have hr := (residue_rules O).times hl hw i hi
  unfold front at hr ⊢
  rw [conv_eq,conv_eq,one_mul,← map_mul,← (agree_dilate ht.product v⁻¹).coeff (by omega : i < 55)] at hr
  have hu := hb.head (by simp [coeff_dilate,ht.w0]) hi
  exact (ht.large.coeff i).unique hu ▸ hr

omit [CharZero K] in
theorem at_seven : Red O (h.coeff 7) 2 := by
  have ht := pr.stage.roots
  obtain ⟨x,hx⟩ := sol.active
  obtain ⟨_,_,hu,_,_,hv,_,_⟩ := ht.aligned hx pr.stage.frame pr.stage.split 7 (by decide)
  have he := (Inner.shell_red O).coeff 7
  rw [shell_coeff (ResidueField O)] at he
  rw [hv.eq he rfl] at hu
  simpa [Parallel.join,slot] using hu

theorem sixth (hb : Bands O (Good.dilate v⁻¹ w) β) : Cong7 O (h.coeff 6) 0 := by
  have st := pr.stage
  have ht := st.roots
  have hu := outer_unit st.frame ht.large ht.w0
  have ha := ((sol.root st.split ht.l0 ht.left).mul (Mod7.refl hu)) 6 (by decide)
  rw [← ht.product.coeff (by decide : 6 < 55),
    shell,show (1+X^7:K[X])^2=1+2*X^7+X^14 by ring,
    add_mul,add_mul,one_mul,mul_assoc,coeff_add,coeff_add,coeff_ofNat_mul,
    coeff_X_pow_mul',coeff_X_pow_mul'] at ha
  norm_num at ha
  apply ha.trans
  have hh := hb.first (by simp [coeff_dilate,ht.w0]) (by decide : 6 < 7)
  have he := (Cong7.refl (st.vel.pow 6).mem).mul hh
  rwa [← Stretch.root pr.nz w 6,show band β 6 = 0 from rfl,mul_zero] at he

end Short

end J2.ThreeNinetyOne.Eleven
