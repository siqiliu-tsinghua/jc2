module

public import J2.Seven348.Triple.Cert.Block146

/-! # The verified certificate forces every parameter to vanish -/

@[expose] public section
namespace J2.Seven348.Triple.Cert
open Polynomial Check.Packed

open Cell

variable {K : Type*} [Field K] [CharP K 17] {x t z y a d b c : K}

theorem rank (h : Known x t z y a d b c db14) : a = 0 ∧ d = 0 ∧ b = 0 ∧ c = 0 := by
  have h := derive15 h
  have h := derive36 h
  have h := derive51 h
  have h := derive63 h
  have h := derive75 h
  have h := derive86 h
  have h := derive96 h
  have h := derive105 h
  have h := derive114 h
  have h := derive122 h
  have h := derive129 h
  have h := derive135 h
  have h := derive141 h
  have h := derive146 h
  have ha := h r147 (by simp only [db150,db149,db148,db147,List.mem_cons]; tauto)
  have hd := h r148 (by simp only [db150,db149,db148,List.mem_cons]; tauto)
  have hb := h r149 (by simp only [db150,db149,List.mem_cons]; tauto)
  have hc := h r150 (List.mem_cons_self ..)
  simpa [Sat,r147,r148,r149,r150] using And.intro ha (And.intro hd (And.intro hb hc))

end J2.Seven348.Triple.Cert
