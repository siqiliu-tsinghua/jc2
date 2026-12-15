module

public import J2.FourteenC.Short
public import J2.LogBlock.Cluster

/-! # The eight roots at zero, with or without an early quintic -/

@[expose] public section
noncomputable section
namespace J2.FourteenC
open Polynomial IsLocalRing Good LogBlock Fourteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
local notation "red" => residue O
local notation "E" => ResidueField O
variable {s : Setup O} {P Q U V A B : O[X]} {a b c d ρ : O} {t : ResidueField O} {i j n m e : ℕ}
variable {u v x y l τ : O} {r : Gauge O 420}

variable [CharZero K] [IsAlgClosed K] [CharP (ResidueField O) 5]

theorem early (z : Zoom 1 P Q b U) (hp : P.natDegree = 8) (hq : Q.natDegree = 4)
    (hd : red z.d = 0) : ∃ t : E, Nonempty (SplitAt 1 z.F z.G z.d t 5 0) := by
  obtain ⟨t,ht,hn,he⟩ := z.early hd
  have hx := order_le_degree (z.F.map red) t
  have hy := order_le_degree (z.G.map red) t
  rw [z.first.monic.natDegree_map,z.first.size,hp] at hx
  rw [z.second.monic.natDegree_map,z.second.size,hq] at hy
  have := possibilities (hx.trans (by decide)) (hy.trans (by decide)) hn he
  exact ⟨t,z.block.split_at (.inl ht) (by omega) (by omega)⟩

theorem short_inner (r : Gauge O 420) (h : Block 1 P Q d U)
    (hp : P.natDegree = 3) (hq : Q.natDegree = 4) (hd : red d = 0) (hn : d ≠ 0)
    (he : 5 ∣ ρ^12*d) : Short r (stretch ρ (reflect 3 P)) 0 := by
  have hr := fixed_rigid (.inr (.inr ⟨hp,hq⟩))
  obtain ⟨hx,hy⟩ := h.still hd hr
  obtain ⟨w⟩ := h.zoom hx hy hd hn (by rw [hp,hq];decide)
  have hu := w.rigid (by intro h₀;contradiction) hr
  have hl := w.inner_level hu
  rw [hp,hq] at hl
  have hi : r.π^35 ∣ ρ*w.ρ := r.inner he (by decide) (by decide) (by decide) hl
  apply short_reflected h.first hp
  intro i h₁
  have hv := w.first.nested w.nz hi (m:=3-i)
    (by rw [hp,Nat.sub_sub_self h₁] : 35*i ≤ 35*(P.natDegree-(3-i)))
  rw [hp,Nat.sub_sub_self h₁] at hv
  exact hv

theorem eight (r : Gauge O 420) (s : Setup O) (h : Fixed 8 4 (5*s.u) P) :
    ∃ τ, red τ = 0 ∧ Short r (reflect 8 P) τ := by
  obtain ⟨hp,Q,U,hq,⟨z⟩⟩ := h.zoom s.low s.ne (by decide)
  rw [z.first.forward z.nz hp]
  by_cases hd : red z.d = 0
  · obtain ⟨t,⟨w⟩⟩ := early z hp hq hd
    have h₁ := w.left
    have h₂ := w.right
    rw [z.first.size,hp] at h₁
    rw [z.second.size,hq] at h₂
    have hf : w.A.natDegree = 3 := by omega
    have hg : w.B.natDegree = 4 := by omega
    have hF : w.F.natDegree = 5 := by
      rw [← w.piece.first.natDegree_map red,w.fp,natDegree_pow,natDegree_X_sub_C,mul_one]
    have hG : w.G = 1 := eq_one_of_monic_natDegree_zero w.piece.second (by
      rw [← w.piece.second.natDegree_map red,w.gq,pow_zero,natDegree_one])
    have hpiece := w.piece
    rw [hG] at hpiece
    have hs := z.order_dvd
    rw [hp,hq] at hs
    obtain ⟨τ,hτ,hV⟩ := quintic_part w.piece.first hF hpiece.pure hs z.rz r
    refine ⟨τ,hτ,?_⟩
    rw [w.first,show 8 = 3+5 by decide,reflect_mul _ _ hf.le hF.le,map_mul]
    exact (short_inner r w.rest hf hg hd (z.source_ne s.ne) hs).mul hV
  have hl := z.level s.unit hd
  rw [hp,hq] at hl
  have ht := r.order hl (by decide) (by decide : 35*height 1 8 4 = 420)
  refine ⟨0,map_zero _,short_reflected z.first.monic (z.first.size.trans hp) ?_⟩
  intro i _
  rw [pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht.dvd i) _

end J2.FourteenC
