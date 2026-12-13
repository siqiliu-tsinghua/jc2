module

public import J2.OneEighty.QuintCorner
public import J2.OneFifty.Terminal
public import J2.Poles.Descent

/-! # A nonzero reversed residue at index 12 -/

@[expose] public section
noncomputable section
namespace J2.OneEighty.Quint.Data
open Residue Polynomial Poles
variable {K : Type*} [Field K] {P Q R W : Plane K} {f : Polynomial K} {J : K}
variable (h : Quint.Data 5 P Q R f J)
include h

theorem monicQ : MonicY Q 40 :=
  ⟨h.table.second.axis_of_level (by decide),
    Double.monic_slice (m := 8) (n := 5) (γ := 5) h.table.second h.second h.monic h.degree⟩

theorem swap :
    localJac 20 16 Q P = MvPolynomial.C (-J)*x K^33 := by
  rw [localJac_swap,map_neg,neg_mul]
  exact congrArg Neg.neg h.equation

theorem sourceQ : Source Q P 20 16 3 := ⟨-J,h.swap⟩

variable [CharZero K] [IsAlgClosed K]

theorem residue (ht : Table Q (P^2) W (5*8) (32*2) 5) : entry W 12 (5*8-1) ≠ 0 := by
  intro he
  obtain ⟨_,_,V,v,_,_,_,_,hh,_,hs,eq⟩ :=
    (ht.forward 128).at_root h.second h.monic h.degree h.root (by decide) (by decide)
      (by decide) (by decide : 12 < 128)
  have hv : entry V 12 (5*(8-5)-1) = 0 := by
    by_contra hn
    obtain ⟨u,k,B,T,hk,hle,hu,hp,hb,hr,hn'⟩ := hh.local_pole (by decide) (by decide) hn
    rw [h.second,order_pow h.monic.ne_zero] at hp
    have hne : u ≠ 0 := fun he => by rw [he,h.root] at hp; omega
    have := h.small u hne
    have hx := hb.power_weight hk hr (by decide) hn' ((h.sourceQ.power 2).centered u) (by omega)
    omega
  rw [he,hv,add_zero] at eq
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  rw [← eq,hc,AlgHom.id_apply,AlgHom.id_apply] at hs
  obtain ⟨u,L,hu,hn,hf⟩ := h.form
  have tt := h.tie
  obtain ⟨A,hd,ha,hb⟩ := Value.power_leading hs (by decide) tt.ap tt.bp tt.second tt.first
    (by decide) (by decide) hf.db
  exact Quint.pole hf hu hn hd (by simpa using ha) hb

theorem outer : Guides Q 20 P 16 16 ∧ OuterOrders Q 40 20 ∧ P ≠ 0 := by
  have hn := pow_ne_zero 5 h.monic.ne_zero
  have ht : Tall Q 20 3 (f^5) := by
    refine ⟨by decide,by decide,layer_border h.second hn _,?_,by rw [natDegree_pow,h.degree]; decide⟩
    apply not_full_of_order hn (z := 0)
    · rw [order_pow h.monic.ne_zero,h.root]; decide
    · rw [order_pow h.monic.ne_zero,h.root,natDegree_pow,h.degree]; decide
  have hp := pow_ne_zero 4 h.monic.ne_zero
  obtain ⟨hg,hw⟩ := ht.outer (layer_border h.first hp 16) (neg_ne_zero.mpr h.jn)
    (by decide : (↑(33:ℕ):ℤ) = 20+16-3) h.swap
  refine ⟨hg,⟨by decide,?_,?_⟩,fun hz => hp (by rw [← h.first,hz,map_zero])⟩
  · rw [MvPolynomial.mem_support_iff,← border_coeff,h.monicQ.border_top]; exact one_ne_zero
  intro w a hy hx ha hQ z
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hw hy hx ha hQ z
  apply Int.natCast_dvd_natCast.mp
  exact ⟨u-5*v,by linear_combination hu-5*hv⟩

theorem witness : OuterWitness Q 40 20 5 := by
  obtain ⟨T,ht⟩ := table (n := 32) h.monicQ (by decide) (γ := 5) (by decide)
    h.table.second h.table.first
  have hj := ht.source (E' := 180) (F' := 144) h.sourceQ (by decide) (by decide) (by decide)
  obtain ⟨W,hw⟩ := table (n := 32*2) h.monicQ (by decide) (γ := 5) (by decide)
    h.table.second (Q := P^2) ((h.table.first.pow 2).mono (by decide))
  have hs := hj.power 2
  rw [← ht.invert_power] at hs
  exact h.outer.2.1.detect (d := 113) (by decide) hw (by decide) hs
    (by decide) (h.residue hw) (by decide) (by decide) (by decide)

end J2.OneEighty.Quint.Data
