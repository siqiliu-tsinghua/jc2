module

public import J2.PureSevens.Local
public import J2.Poles.Opposed
public import J2.Cover.Masses
public import J2.ThreeTwentyNine.Eight
public import J2.Residue.SingleSeries

/-! # One or two sevenfold roots at the slope-six crossing -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyNine
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K}

theorem thirtyThird (g : Routed P Q H z 2 3 90 18 90 18 6 1 18 5 7 ⟨90,18,[]⟩) : False := by
  classical
  obtain ⟨T,ht⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,R,J,h,hw,hb,hz⟩ := single_series g.toBranch ht
    (ht.only_center g.centered (by decide)) (by decide) (N := 128) (by decide)
    (e := 24) rfl (w := 5) (by decide) (.inl (by decide))
  rw [h.first] at hb
  have he := hz 20 (by decide) (by decide)
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 90 18 6 1 18 5 7).corners 2 3 =
    [(0,[7,3,3,2]),(0,[7,7,1])] by decide +kernel] at hc
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc
  let f := GD.unitLeading (col H)
  have hcol := g.toBranch.column_positions ho
  have hs : f.rootMultiplicity 0 = 3 := by
    unfold f
    rw [hcol.order_zero,← Opposite.masses_total]
    rcases hc with ⟨_,hc⟩|⟨_,hc⟩ <;> rw [hc] <;> rfl
  obtain ⟨xs,hn,hd,ho',hl⟩ := Cover.large hcol 3
  have ht (x) (hx : x ∈ xs) : f.rootMultiplicity x = 7 := by
    obtain ⟨hm,hh⟩ := ho' x hx
    unfold f
    rcases hc with ⟨_,hc⟩|⟨_,hc⟩ <;> simp [hc] at hm <;> omega
  have hu (x : K) (hx : x ∉ xs) : f.rootMultiplicity x ≤ 3 := by
    by_cases he : x = 0
    · rw [he,hs]
    exact hl x he hx
  rcases hc with ⟨_,hc⟩|⟨_,hc⟩
  · rw [hc] at hd
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 from hd)
    have ha := ht a (by simp)
    have hv := hw.select (z := a) (k := 14) (i := 20)
      (by rw [hb,order_pow h.monic.ne_zero,ha]) (by decide) (by decide) (by decide)
      h.source (by
        intro x hx _
        have hh := hu x (by simp [hx])
        unfold f at hh
        rw [hb,order_pow h.monic.ne_zero]
        constructor <;> omega)
    rw [he] at hv
    exact PureSevens.single h ha hv
  rw [hc] at hd
  obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp (show xs.length = 2 from hd)
  have hab : a ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  have ha := ht a (by simp)
  have hb' := ht b (by simp)
  obtain ⟨d,_,hd⟩ := (Opposite.masses_mem L).mp (show 1 ∈ Opposite.masses L by simp [hc])
  have hd' : d ≠ 0 := fun he => by rw [he,rootMultiplicity_eq_zero hcol.nz] at hd; omega
  have hd'' : f.rootMultiplicity d = 1 := by rw [hcol.order hd',pow_one,hd]
  have base : PureSevens.Base f a b d :=
    ⟨⟨hd',by rintro rfl; omega,by rintro rfl; omega,by rintro rfl; omega,
      by rintro rfl; omega,hab⟩,hs,hd'',ha,hb'⟩
  obtain ⟨v,h₁,h₂⟩ := h.opposed ⟨_,_,hw,he⟩ ha hb' (by decide) (by decide) hab
    (p := 3) (fun x hx hy => hu x (by simp [hx,hy])) (by decide) (i := 20)
    (by decide) (by decide)
  exact PureSevens.coupled h base h₁ h₂

end J2.ThreeTwentyNine
