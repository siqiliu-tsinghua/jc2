module

public import J2.SixOrigin.Order
public import J2.LogBlock.Cluster

/-! # The three early splits and the scale of the fixed block -/

@[expose] public section
noncomputable section
namespace J2.SixOrigin
open Polynomial IsLocalRing Good LogBlock Fourteen SixMark

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}

variable {u v k x y z l τ : O} {σ : ℕ → ResidueField O} {D : ℕ}
variable {W : Zoom 1 P s.G (5*s.u) U}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem cases_at (h : Frame s P V) (hd : red W.d = 0) :
    ∃ t : E, Nonempty (SplitAt 1 W.F W.G W.d t 5 0) ∨
      Nonempty (SplitAt 1 W.F W.G W.d t 4 5) ∨ Nonempty (SplitAt 1 W.F W.G W.d t 3 10) := by
  obtain ⟨t,ht,hn,he⟩ := W.early hd
  have hx := order_le_degree (W.F.map red) t
  have hy := order_le_degree (W.G.map red) t
  rw [W.first.monic.natDegree_map,W.first.size,h.six] at hx
  rw [W.second.monic.natDegree_map,W.second.size,s.Gdegree] at hy
  have hh := possibilities (hx.trans (by decide)) hy hn he
  refine ⟨t,?_⟩
  by_cases h₅ : (W.F.map red).rootMultiplicity t = 5
  · exact .inl (W.block.split_at (.inl ht) h₅ (by omega))
  by_cases h₄ : (W.F.map red).rootMultiplicity t = 4
  · exact .inr (.inl (W.block.split_at (.inl ht) h₄ (by omega)))
  exact .inr (.inr (W.block.split_at (.inl ht) (by omega) (by omega)))

/-- The fixed block still present at zero has a rigid second scale. -/
theorem fixed (h : Frame s P V) (hd : red W.d = 0)
    (p : SplitAt 1 W.F W.G W.d t i j) (hi : m+i = 6) (hj : n+j = 14)
    (hn : 0 < m+n) (hr : Rigid 1 m n) :
    p.A.natDegree = m ∧ p.F.natDegree = i ∧
    ∃ θ : O, θ ≠ 0 ∧ red θ = 0 ∧ LogBlock.Level (θ^(m+n)) W.d ∧
      LogBlock.Level (θ^m) (p.A.coeff 0) ∧
      ∀ l : ℕ, θ^l ∣ (reflect m p.A ^ 4).coeff l := by
  have hl := p.left
  have hu := p.right
  rw [W.first.size,h.six] at hl
  rw [W.second.size,s.Gdegree] at hu
  have ha : p.A.natDegree = m := by omega
  have hb : p.B.natDegree = n := by omega
  have hx : Rigid 1 p.A.natDegree p.B.natDegree := by rw [ha,hb];exact hr
  obtain ⟨hp,hq⟩ := p.rest.still hd hx
  obtain ⟨w⟩ := p.rest.zoom hp hq hd (W.source_ne s.ne)
    (by rw [ha,hb,height];omega)
  have hw := w.rigid (by intro he;contradiction) hx
  have hv := w.inner_level hw
  rw [ha,hb,show height 1 m n = m+n by unfold height;omega] at hv
  refine ⟨ha,by rw [← p.piece.first.natDegree_map red,p.fp,natDegree_pow,
    natDegree_X_sub_C,mul_one],w.ρ,w.nz,w.rz,hv,?_,?_⟩
  · rw [w.first.coeff w.nz,ha,Nat.sub_zero]
    exact LogBlock.Level.of_unit (w.block.off_zero hw) rfl
  intro l
  rw [w.first.forward w.nz ha,← map_pow,stretch_coeff]
  exact dvd_mul_left ..

end J2.SixOrigin
