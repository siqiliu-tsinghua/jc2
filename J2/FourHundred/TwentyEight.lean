module

public import J2.FourHundred.SixTenInput

/-! # Recovering the finite axis at the double root on track 28 -/

@[expose] public section
noncomputable section
namespace J2.FourHundred
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H U V : Plane K} {f : K[X]} {z J a : K}

namespace SixTen

theorem undo {u m : ℕ} (h : Bound (mixed u 1) P (↑(u*m:ℕ))) :
    Bound (inward ↑u ↑(1:ℕ)) (reindex (mixed u 1) (↑(u*m:ℕ)) 1 P)
      (-((↑u:ℤ)*m)) ∧
    initialCol (reindex (mixed u 1) (↑(u*m:ℕ)) 1 P) u 1 m = border P := by
  have hp := Cover.original_bound h 1
  rw [map_one,one_mul] at hp
  refine ⟨by rw [← Nat.cast_mul]; exact hp,?_⟩
  have hh := h.undo_cover
  rw [show ramify 1 P = P by simp [ramify,zoom]] at hh
  have hz : zoom u 1 = scaleY ((X:K[X])^u) := by simp [zoom,scaleY]
  rw [← hz,zoom_eq hp] at hh
  rw [initialCol,← Nat.cast_mul]
  exact congrArg border (mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero _)) hh)

variable [CharZero K] [IsAlgClosed K]

theorem Setup.exclude (s : Setup P Q U V f J) (hz : z ≠ 0)
    (h₀ : f.rootMultiplicity 0 = 2) (h₁₂ : f.rootMultiplicity z = 12)
    (hs : f.rootMultiplicity a = 1) : False := by
  have ho (t : K) : (f.comp (X+C z)).rootMultiplicity t = f.rootMultiplicity (t+z) := by
    rw [order_comp s.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have sc : Scene (center z U) (center z V) (f.comp (X+C z)) J (-z) :=
    ⟨s.toFace.translate z,by rw [ho,zero_add,h₁₂],by rw [ho,neg_add_cancel,h₀]⟩
  obtain ⟨B,M,t,hc⟩ := s.table z
  have hv := sc.vanish t hc
  have inv (R : Plane K) : center (-z) (center z R) = R := by
    simp [center,subst_subst,add_assoc]
  have hd := AxisFour.degree s.leftB (by decide) (by decide) (k:=2) rfl s.monic.ne_zero h₀
    (s.leftU ▸ s.first)
  have he := AxisFour.degree s.rightB (by decide) (by decide) (k:=2) rfl s.monic.ne_zero h₀
    (s.rightV ▸ s.second)
  obtain ⟨hp',hA⟩ := undo (u:=5) (m:=6) s.leftB
  obtain ⟨hq',hB⟩ := undo (u:=5) (m:=10) s.rightB
  have hu : initialCol U 5 1 6 = border P := by rw [s.leftU]; exact hA
  have hq : initialCol V 5 1 10 = border Q := by rw [s.rightV]; exact hB
  have hgap : Orbit360.Quint.AxisZero (border P) (border Q) := by
    have h := hv.unit_leading (by simp [hz]) (by decide) (a:=5) (b:=1) (n:=6)
      (by decide) (by decide) (by rw [inv,s.rightV]; exact hq')
      (by rw [inv,s.leftU]; exact hp') (by decide) (by decide)
      (by rw [inv,hq,he])
    simpa only [inv,hq,hu,Orbit360.Quint.AxisZero] using h
  obtain ⟨i,hi⟩ := CommonRow.index s.toFace (z:=0) (by omega) (by omega)
  have hh := hi.last (z:=a) (by rw [hs]; decide)
  subst i
  obtain ⟨F,G,hF,hG,_⟩ := hi.witness
  rw [s.leftU,s.rightV] at hG
  refine Orbit360.Quint.obstruction (Orbit360.Quint.near_border hF) hd he ?_ hgap
    (by simpa using AxisFour.regular s.kell (one_ne_zero : (1:K) ≠ 0) (one_ne_zero : (1:K) ≠ 0))
  obtain ⟨ht,hu⟩ := hF.global s.leftB s.rightB 1
  rw [← hu] at hG
  exact AxisFour.upper ht (by decide) (fun _ _ hn => hG.min hn) (by decide)

end SixTen

theorem track28 [CharZero K] [IsAlgClosed K] (g : Routed P Q H z 3 5 65 15 65 15 5 1 10 4 12 ⟨65,5,[]⟩) :
    False := by
  classical
  obtain ⟨P',Q',U,V,J,s⟩ := SixTen.input g
  obtain ⟨L,κ,ho,hz⟩ := g.toBranch.positions
  have ht := g.toBranch.column_positions ho
  have hc := g.toBranch.corners ho hz
  rw [show (Sieve.Edge.mk 65 15 5 1 10 4 12).corners 3 5 = [(0,[12,1])] by decide +kernel,
    List.mem_singleton,Prod.mk.injEq] at hc
  obtain ⟨a,ha,h₁⟩ := (Opposite.masses_mem L).mp
    (show 1 ∈ Opposite.masses L by rw [hc.2]; decide)
  have hn : a ≠ 0 := by
    intro e
    subst a
    exact ht.nz ((mem_roots ht.ne).mp (Multiset.mem_toFinset.mp ha))
  refine s.exclude (pow_ne_zero 5 g.root_ne) ?_ ?_ (a:=a) ?_
  · rw [GD.unit_order g.col_ne]
    have := g.col_zero
    omega
  · rw [ht.order (pow_ne_zero 5 g.root_ne),pow_one,hz]
  · rw [ht.order hn,pow_one,h₁]

end J2.FourHundred
