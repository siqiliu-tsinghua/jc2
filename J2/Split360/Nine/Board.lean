module

public import J2.Split360.Minor
public import J2.TwoForty.Sixth

/-! # Two equal horizontal centres for the 30 + 30 path -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w e x₀ y₀ J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Sieve Opposite

theorem roots12 (h : Horizontal P Q T 3 5 60 12) (hc : Centered P Q 3 5 60 12 30) :
    ∃ b : K, b ≠ 0 ∧ (row T).rootMultiplicity b = 30 := by
  obtain ⟨_,_,M,B,u,v,D,c,k,path,g,he,hm⟩ :=
    h.routed (t := 0) (by rw [h.order_zero hc]; decide)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hx : track 3 5 60 12 M B u v D c k path (masses (row T)) ∈ afterNine 360 360 := by
    refine List.mem_filter.mpr ⟨g.remaining_mem hm,?_⟩
    rw [Bool.not_eq_true',← Bool.not_eq_true]
    intro hn
    simp only [Track.nine,track,Nat.add_sub_cancel] at hn
    exact nine_excludes g.centered.toNormal hn
  have ha : (afterNine 360 360).all (fun w => decide
      (w.candidate.shape.r = 3 → w.candidate.shape.s = 5 → w.height = 12 → w.route.endpoint = 30 →
       w.horizontal = [30,30])) = true := by
    rw [to360]
    decide +kernel
  have hv : masses (row T) = [30,30] :=
    of_decide_eq_true (List.all_eq_true.mp ha _ hx) rfl rfl rfl (he.trans (h.order_zero hc))
  exact companion h.ne (h.order_zero hc) (by decide) (by rw [hv];decide)

theorem site12 (h : Horizontal P Q T 3 5 60 12) (hc : Centered P Q 3 5 60 12 30)
    (ht : (row T).rootMultiplicity t = 30) :
    ∃ H z, Routed (translateX t P) (translateX t Q) H z 3 5 60 12 30 12 3 1 6 2 10 ⟨30,3,[]⟩ := by
  obtain ⟨H,z,M,B,u,v,D,c,k,path,g,_,hg⟩ :=
    h.row_site hc (by decide) (by rw [ht];decide : 12 < (row T).rootMultiplicity t)
      (lo := 360) (hi := 360) (by decide) (by decide)
  have hs : rowSites (afterNine 360 360) 3 5 60 12 30 =
      [(⟨30,12,3,1,6,2,10⟩,⟨30,3,[]⟩)] := by rw [to360]; decide +kernel
  rw [hs,List.mem_singleton] at hg
  cases hg
  exact ⟨H,z,g⟩

structure Board (P Q T : Plane K) (b u v J : K) : Prop where
  horizontal : Horizontal P Q T 3 5 60 12
  centered : Centered P Q 3 5 60 12 30
  left : b ≠ 0
  second : (row T).rootMultiplicity b = 30
  mother : GD.unitLeading (row T) = pair b^30
  firstUnit : u ≠ 0
  secondUnit : v ≠ 0
  chart : Face 3 5 12 1 60 (topY 36 (MvPolynomial.C u*P))
    (topY 60 (MvPolynomial.C v*Q)) (pair b^30) J

theorem board (h : Horizontal P Q T 3 5 60 12) (hc : Centered P Q 3 5 60 12 30) :
    ∃ b u v J, Board P Q T b u v J := by
  obtain ⟨b,hb,ho⟩ := roots12 h hc
  have hz := h.order_zero hc
  have hu : GD.unitLeading (row T) = pair b^30 := by
    rw [two_roots (GD.unit_monic h.ne) hb (by rw [GD.unit_degree h.ne,h.degree] :
      (GD.unitLeading (row T)).natDegree=30+30) ((GD.unit_order h.ne 0).trans hz)
      ((GD.unit_order h.ne b).trans ho),pair,mul_pow]
  have col := CommonRow.horizontal h one_ne_zero one_ne_zero
    (z := 0) (by rw [hz];decide) (by rw [hz];decide)
  rw [map_one,one_mul,one_mul] at col
  obtain ⟨u,hu₁,hp⟩ := normalize h.ne col.first
  obtain ⟨v,hv₁,hq⟩ := normalize h.ne col.second
  obtain ⟨J,hJ,hj⟩ := (CommonRow.horizontal h hu₁ hv₁
    (z := 0) (by rw [hz];decide) (by rw [hz];decide)).source
  obtain ⟨S,hS⟩ := h.clock
  refine ⟨b,u,v,J,h,hc,hb,ho,hu,hu₁,hv₁,?_⟩
  rw [← hu,topY,topY,reindex_C_mul,reindex_C_mul]
  exact ⟨by decide,by decide,by decide,by decide,by decide,GD.unit_monic h.ne,
    (GD.unit_degree h.ne).trans h.degree,⟨_,GD.unit_clock hS⟩,hp,hq,hJ,hj⟩

theorem shape (g : Branch P Q H z 72 3 5 30 12 3 1 6 2 10)
    (hf : Face 3 5 6 2 12 U V (GD.unitLeading (col H)) J) :
    Face 3 5 6 2 12 U V (X^2*(X-C (z^3))^10) J := by
  obtain ⟨L,κ,ho,hz,hm⟩ := g.support
  rw [show (Sieve.Edge.mk 30 12 3 1 6 2 10).positive 3 5 = [(0,[10])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hm
  have hd : L.natDegree = 10 := by rw [← Opposite.masses_total,hm.2]; rfl
  have hn := pow_ne_zero 3 g.root_ne
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 2 := by
    rw [GD.unit_order g.col_ne,g.column_mass ho,hd]
  have ht : (GD.unitLeading (col H)).rootMultiplicity (z^3) = 10 := by
    rw [GD.unit_order g.col_ne,g.orbit_order ho hn,pow_one,hz]
  rw [two_roots hf.monic hn hf.degree h₀ ht] at hf
  exact hf

end J2.Split360.Nine
