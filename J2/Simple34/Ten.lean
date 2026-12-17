module

public import J2.Simple34.Seven
public import J2.TwoFiftyTwo.LevelTwo.ThreeSum

/-! # Three orbits with optional amplitudes and a nonzero central residue -/

@[expose] public section
noncomputable section
namespace J2.Simple34
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H : Plane K} {f L : K[X]} {z v J : K}

open TwoFiftyTwo.LevelTwo

theorem three (h : Face 3 4 4 10 10 P Q f J) (ho : Orbits f L 3 1)
    (hl : Opposite.masses L = [1,1,1])
    (hp : Grid P 8 3 (-240)) (hq : Grid Q 8 3 (-320))
    (hv : AtIndex (P^2) (Q^2) 60 128 9 0) : False := by
  obtain ⟨S,hS⟩ := h.clock
  obtain ⟨a,ha,rfl⟩ := positions hS ho h.monic hl
  have ht : Decade 6 128 9 0 2 (P^2) (Q^2) f 9 J := by
    refine ⟨h.monic,h.degree,⟨1,one_ne_zero,?_⟩,
      (hp.pow 2).character (by decide) (by decide) (by decide),
      (hq.pow 2).character (by decide) (by decide) (by decide),
      by decide,by decide,by decide,h.jn,?_⟩
    · rw [map_pow,h.first,← pow_mul,map_one,one_mul]
    intro w hw v hw'
    rw [map_pow,map_pow] at hw'
    obtain ⟨A,B,T,g,hd,he,hdiv,hg⟩ := read h hw (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 3 1) rfl (d := 1) rfl (by decide) rfl (by decide) hw'
    by_cases hz : w = 0
    · subst w
      have gs := hg rfl rfl (-240) (-320)
        (by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hp)
        (by simpa only [center,map_zero,add_zero,subst_id,AlgHom.id_apply] using hq)
      exact .inr (by simpa using thirds gs (by simp [h.jn]) hd he hdiv)
    rcases integral g (by simp [h.jn]) hd he hdiv with e|e
    · exact .inl ⟨e,hz⟩
    exact .inr (by simpa using e)
  exact ht.impossible ho ha hl hv

theorem ten (h : Chart P Q 3 4 28 6 10) (hp : Parent P 3 28 14)
    (hv : Value (P^2) (Q^2) (2*(3*10)) 512 59 0) : False := by
  obtain ⟨U,V,a,b,d,e,path,c,t,u,he|⟨hlt,H,g,hm⟩⟩ := h.resolve
  · exact absurd (c.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hl⟩ := Cluster.split c (transfer hp path.border_eq.1)
    (grid_one _) (grid_one _) t u hlt g hm
  rw [show live 3 4 28 6 14 0 1 10 = [⟨8,3,4,10,1,[1,1,1]⟩] by decide +kernel,
    List.mem_singleton,Choice.mk.injEq] at hl
  obtain ⟨rfl,rfl,rfl,rfl,h₀,h₁⟩ := hl
  rw [h₀] at ho
  obtain ⟨α,β,J,ha,_,hf⟩ := c.split_coordinates t u g
  apply three hf ho h₁
  · have hg : Grid (focus 8 3 30 U) 8 3 (-240) := by
      simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
        Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one U).zero_child t.first
    simpa only [zero_add] using (grid_C α 8 3).mul hg
  · have hg : Grid (focus 8 3 40 V) 8 3 (-320) := by
      simpa only [focus,centerFace,map_zero,add_zero,subst_id,AlgHom.id_apply,
        Nat.mul_zero,mul_zero,zero_sub,mul_one] using! (grid_one V).zero_child t.second
    simpa only [zero_add] using (grid_C β 8 3).mul hg
  exact ((path.ratio hv (by decide)).next_ratio (by decide) t.ap t.bp t.first
    t.second (j := 9) (M := 128) rfl (by decide)).scale_ratio ha β

theorem three_orbits (g : Routed P Q H z 3 4 70 14 70 14 7 1 28 6 10 ⟨70,14,[]⟩) : False := by
  obtain ⟨_,_,h,hp,hv⟩ := input g.toBranch (.inr rfl)
  exact ten h hp hv

end J2.Simple34
