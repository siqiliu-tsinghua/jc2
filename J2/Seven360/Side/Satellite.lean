module

public import J2.CommonRow.Compatible
public import J2.Residue.ChildDelay
public import J2.Residue.FirstWidth

/-! # Delay at the exterior fourfold roots -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Side

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}


open CommonRow Cluster Opposite

theorem silent (h : Face 2 3 24 10 24 P Q f J)
    (hi : Index 2 3 24 110 P Q f 102) (hz : f.rootMultiplicity z = 4)
    (hl : i ≤ 35) (G : Plane K) : Silent P (G*Q) 2 4 400 i z := by
  have hc := h.chart hz (by decide)
  obtain ⟨U,V,H,a,b,d,e,L,path,ht,t,c,g,ho,hw⟩ := hi.choices hz hc hc.parent_index (by decide)
  have hs : ((live 2 3 24 10 4 0 1 4).filter (compatible 2 3 24 102)).all
      (fun w => decide (w.a = 4 ∧ w.b = 1 ∧ w.d = 8 ∧ w.e = 6 ∧
        w.zero ≤ 1 ∧ ∀ m ∈ w.orders, m ≤ 1)) = true := by decide +kernel
  obtain ⟨rfl,rfl,rfl,rfl,hz₀,hms⟩ := of_decide_eq_true (List.all_eq_true.mp hs _ hw)
  obtain ⟨α,T,hT⟩ := path.carry
  intro v hv
  by_cases h₀ : i < 20
  · exact hT.early hv (by decide) t.ap t.bp t.first t.second
      (d := 0) (by rw [pow_zero]; exact one_dvd _) (by omega) (by decide)
  have hv' := hT.descend hv (by decide) t.ap t.bp t.first t.second
    (d := 0) (by rw [pow_zero,one_mul]) (j := i-20) (by omega) (L := 80) (by decide)
  apply ht.after_split t c g hv' (by omega)
  intro w m hm hw'
  have hm' : m ≤ 1 := by
    rw [← hw']
    by_cases h₀ : w = 0
    · rwa [h₀]
    have he := ho.order h₀
    rw [GD.unit_order (g.col_ne t.bp)] at he
    apply hms
    exact (masses_mem _).mpr ⟨_,(GD.root_mem ho.ne).mpr (he ▸ hw'.symm ▸ hm),he.symm⟩
  rw [show m = 1 by omega]
  exact .inl ⟨by decide,by omega⟩


def Quiet (P Q : Plane K) (b d : ℕ) : Prop :=
  ∀ {G : Plane K} {i : ℕ} {a : K}, i ≤ d →
    AtIndex P (G*Q) 48 400 i a → Value P (G*Q) (2*b) 400 i a

theorem quiet (h : Face 2 3 24 10 24 P Q f J)
    (hi : Index 2 3 24 110 P Q f 102) (hz : f.rootMultiplicity 0 = 12)
    (ho : Orbits f M 3 12) (hm : masses M = [4]) : Quiet P Q 12 35 := by
  rintro G i a hl ⟨B,R,hB,rfl⟩
  have hb := hB.border_of_degree (by decide) (h.monic.pow 2)
    (by rw [natDegree_pow,h.degree]) one_ne_zero (by rw [map_one,one_mul,h.first])
  have hr : (border B).rootMultiplicity 0 = 24 := by
    rw [hb,order_pow h.monic.ne_zero,hz]
  suffices Value (center 0 P) (center 0 (G*Q)) 24 400 i (entry R i (48-1)) by
    simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using this
  apply hB.select_local hr (by decide) (by decide) (by omega)
  intro t k w ht hk he hv
  rw [h.first,order_pow h.monic.ne_zero] at he
  have ha : f.rootMultiplicity t = 4 := by
    rw [ho.order ht] at he ⊢
    have hh := (masses_mem M).mpr ⟨t^3,(GD.root_mem ho.ne).mpr (by omega),rfl⟩
    simpa [hm] using hh
  rw [ha] at he
  subst k
  exact silent h hi ha hl G _ hv
end Side

end J2.Seven360
