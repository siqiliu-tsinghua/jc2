module

public import J2.FourteenB.Nine
public import J2.LogBlock.Cluster

/-! # The two possible views of an early split of nine roots -/

@[expose] public section
noncomputable section
namespace J2.FourteenB
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j k n m e : ℕ}
variable {u v x y z l τ : O} {r : Gauge O 2200}


variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

/-- Before reaching the terminal scale, the only partition has sizes five and four. -/
theorem early (w : Zoom 0 P Q b U) (hp : P.natDegree = 9) (hq : Q.natDegree = 5)
    (hc : P.coeff 8 = 0) (hd : red w.d = 0) :
    ∃ V A B H W : O[X], w.F = A*V ∧ Block 0 A B w.d H ∧ A.natDegree = 4 ∧
      B.natDegree = 5 ∧ V.Monic ∧ V.natDegree = 5 ∧ derivative V = C w.d*W := by
  obtain ⟨t,ht,hn,he⟩ := w.early hd
  have hF := w.first.size.trans hp
  have hG := w.second.size.trans hq
  rw [w.first.coeff w.nz] at hc
  have h₈ := (mul_eq_zero.mp hc).resolve_left (pow_ne_zero _ w.nz)
  have hx := centered_bound (w.first.monic.map red)
    (by rw [w.first.monic.natDegree_map,hF,Ne,CharP.cast_eq_zero_iff _ 5];decide)
    (by rw [w.first.monic.natDegree_map,hF,coeff_map,h₈,map_zero]) ht
  have hy := order_le_degree (w.G.map red) t
  rw [w.first.monic.natDegree_map,hF] at hx
  rw [w.second.monic.natDegree_map,hG] at hy
  have hh := possibilities hx.le (hy.trans (by decide)) hn he
  by_cases h : (w.F.map red).rootMultiplicity t = 5
  · obtain ⟨p⟩ := w.block.split_at (.inr rfl) h
      (by omega : (w.G.map red).rootMultiplicity t = 0)
    have h₁ := p.left
    have h₂ := p.right
    have hm : p.G = 1 := eq_one_of_monic_natDegree_zero p.piece.second (by
      rw [← p.piece.second.natDegree_map red,p.gq,pow_zero,natDegree_one])
    have hb := p.piece
    rw [hm] at hb
    exact ⟨p.F,p.A,p.B,p.U,p.V,p.first,p.rest,by omega,by omega,p.piece.first,
      by rw [← p.piece.first.natDegree_map red,p.fp,natDegree_pow,natDegree_X_sub_C,mul_one],
      hb.pure⟩
  obtain ⟨p⟩ := w.block.split_at (.inr rfl)
    (by omega : (w.F.map red).rootMultiplicity t = 4)
    (by omega : (w.G.map red).rootMultiplicity t = 5)
  have h₁ := p.left
  have h₂ := p.right
  have hm := eq_one_of_monic_natDegree_zero p.rest.second (by omega)
  have hb := p.rest
  rw [hm] at hb
  exact ⟨p.A,p.F,p.G,p.V,p.U,p.first.trans (mul_comm ..),p.piece,
    by rw [← p.piece.first.natDegree_map red,p.fp,natDegree_pow,natDegree_X_sub_C,mul_one],
    by rw [← p.piece.second.natDegree_map red,p.gq,natDegree_pow,natDegree_X_sub_C,mul_one],
    p.rest.first,by omega,hb.pure⟩

theorem split (w : Zoom 0 P Q b U) (hp : P.natDegree = 9) (hq : Q.natDegree = 5)
    (hc : P.coeff 8 = 0) (hd : red w.d = 0) (hn : b ≠ 0) :
    ∃ (V A B H W : O[X]) (a : O) (z : Zoom 0 A B w.d H),
      w.F = taylor a A*V ∧ A.Monic ∧ A.natDegree = 4 ∧ A.coeff 3 = 0 ∧
      B.natDegree = 5 ∧ red z.d ≠ 0 ∧ V.Monic ∧ V.natDegree = 5 ∧ derivative V = C w.d*W := by
  obtain ⟨V,A,B,H,W,he,hh,ha,hb,hv,hv',hl⟩ := early w hp hq hc hd
  obtain ⟨t,ht,ht'⟩ := hh.together hd (moving_rigid (.inl ⟨ha,hb⟩)) (by omega)
  rw [ha,sub_eq_add_neg,← map_neg] at ht
  rw [hb,sub_eq_add_neg,← map_neg] at ht'
  obtain ⟨a,F,G,L,_,ha,hf,hg,hm,⟨z⟩⟩ := hh.center ht ht'
    (by rw [Ne,CharP.cast_eq_zero_iff _ 5];decide) hd (w.source_ne hn) (by decide)
  have h₃ := (hm rfl).2
  rw [hf] at h₃
  have hu := hh.first
  rw [ha,Monic,leadingCoeff_taylor] at hu
  exact ⟨V,F,G,L,W,a,z,by rw [he,ha],hu,hf,h₃,hg,
    z.rigid hm (moving_rigid (.inl ⟨hf,hg⟩)),hv,hv',hl⟩

end J2.FourteenB
