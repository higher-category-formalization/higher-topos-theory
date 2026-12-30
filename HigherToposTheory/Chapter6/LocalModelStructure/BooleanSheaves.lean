module

public import HigherToposTheory.Chapter6.LocalModelStructure.BooleanLocalization
public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.Order.Zorn

/-!
# Simplicial sheaves on complete Boolean algebras

Proves the two Zorn-based structural theorems for simplicial sheaves `sShv B` on a complete
Boolean algebra `(B, frameTopology B)`:

1. **Boolean local-to-global (Zorn #1):** every covering sieve refines to a pairwise disjoint cover,
   every epimorphism of sheaves of sets is objectwise surjective, and local simplicial lifting
   implies pointwise simplicial lifting.
2. **Injective-local collapse (Zorn #2):** every pointwise trivial Kan fibration in `sShv B` has
   the right lifting property against every monomorphism in `sShv B`.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

/-! ### Section 0: Simplicial sheaves and degreewise sheafification -/

section SimplicialSheafSetup

variable (B : Type u) [CompleteBooleanAlgebra B]

/-- The category of simplicial sheaves of `Type u` on `(B, frameTopology B)`. -/
abbrev sShv : Type (u + 1) := SimplicialObject (Sheaf (frameTopology B) (Type u))

/-- Degreewise sheafification `(Bᵒᵖ ⥤ SSet.{u}) ⥤ sShv B`. -/
@[expose] def sSheafify : (Bᵒᵖ ⥤ SSet.{u}) ⥤ sShv B :=
  (presheafSSetEquiv B).functor ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ (Bᵒᵖ ⥤ Type u)
      (Sheaf (frameTopology B) (Type u))).obj (presheafToSheaf (frameTopology B) (Type u))

/-- Adjunction `sSheafify B ⊣ sShvToPSh B`. -/
@[expose] def sSheafifyAdjunction : sSheafify B ⊣ sShvToPSh B :=
  (presheafSSetEquiv B).toAdjunction.comp
    (Adjunction.whiskerRight SimplexCategoryᵒᵖ
      (sheafificationAdjunction (frameTopology B) (Type u)))

/-- The degreewise sheafification unit `P ⟶ (sShvToPSh B).obj ((sSheafify B).obj P)`. -/
@[expose] def sToSheafify (P : Bᵒᵖ ⥤ SSet.{u}) : P ⟶ (sShvToPSh B).obj ((sSheafify B).obj P) :=
  (sSheafifyAdjunction B).unit.app P

instance : (sSheafify B).IsLeftAdjoint := (sSheafifyAdjunction B).isLeftAdjoint

instance : PreservesColimits (sSheafify B) :=
  (sSheafifyAdjunction B).leftAdjoint_preservesColimits

instance : PreservesFiniteLimits (sSheafify B) := by
  dsimp only [sSheafify]
  have : PreservesFiniteLimits
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Bᵒᵖ ⥤ Type u)
        (Sheaf (frameTopology B) (Type u))).obj (presheafToSheaf (frameTopology B) (Type u))) := by
    refine ⟨fun J _ _ ↦ ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩⟩
    apply evaluationJointlyReflectsLimits
    intro n
    exact isLimitOfPreserves (presheafToSheaf (frameTopology B) (Type u))
      (isLimitOfPreserves ((evaluation _ _).obj n) hc)
  exact comp_preservesFiniteLimits _ _

instance : (sShvToPSh B).Full := by
  dsimp only [sShvToPSh]
  have : ((Functor.whiskeringRight SimplexCategoryᵒᵖ
      (Sheaf (frameTopology B) (Type u)) (Bᵒᵖ ⥤ Type u)).obj
      (sheafToPresheaf (frameTopology B) (Type u))).Full :=
    { map_surjective := fun {X Y} f ↦
        ⟨{ app := fun n ↦ ⟨f.app n⟩
           naturality := fun _ _ θ ↦ Sheaf.hom_ext (f.naturality θ) }, rfl⟩ }
  exact Functor.Full.comp _ _

instance : (sShvToPSh B).Faithful := by
  dsimp only [sShvToPSh]
  have : ((Functor.whiskeringRight SimplexCategoryᵒᵖ
      (Sheaf (frameTopology B) (Type u)) (Bᵒᵖ ⥤ Type u)).obj
      (sheafToPresheaf (frameTopology B) (Type u))).Faithful :=
    { map_injective := fun {X Y} {f g} h ↦ by
        apply NatTrans.ext; funext n; apply Sheaf.hom_ext
        exact congrArg (fun α ↦ α.app n) h }
  exact Functor.Faithful.comp _ _

/-- The counit of `sSheafify B ⊣ sShvToPSh B` is an isomorphism since `sShvToPSh B` is fully
faithful. -/
instance isIso_sSheafifyAdjunction_counit : IsIso (sSheafifyAdjunction B).counit :=
  inferInstance

/-- Degreewise sheafification of an already-sheafified simplicial sheaf is an isomorphism. -/
instance isIso_sToSheafify_sShvToPSh (X : sShv B) :
    IsIso (sToSheafify B ((sShvToPSh B).obj X)) := by
  have htri := (sSheafifyAdjunction B).right_triangle_components X
  have : IsIso (sToSheafify B ((sShvToPSh B).obj X) ≫
      (sShvToPSh B).map ((sSheafifyAdjunction B).counit.app X)) := by
    change IsIso ((sSheafifyAdjunction B).unit.app ((sShvToPSh B).obj X) ≫
      (sShvToPSh B).map ((sSheafifyAdjunction B).counit.app X))
    rw [htri]; exact inferInstanceAs (IsIso (𝟙 _))
  exact IsIso.of_isIso_comp_right (sToSheafify B ((sShvToPSh B).obj X))
    ((sShvToPSh B).map ((sSheafifyAdjunction B).counit.app X))

end SimplicialSheafSetup

/-! ### Section 1: Boolean local-to-global (Zorn #1) -/

section BooleanLocalToGlobal

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Any sheaf of sets on a complete Boolean algebra has a unique section over `⊥`. -/
@[instance_reducible] def unique_sheaf_bot (F : Sheaf (frameTopology B) (Type u)) :
    Unique (F.obj.obj (op (⊥ : B))) := by
  let S : Sieve (⊥ : B) := ⊥
  have hS : S ∈ frameTopology B ⊥ := by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · exact bot_le
  have hsh := (isSheaf_iff_isSheaf_of_type (frameTopology B) F.obj).1 F.property S hS
  let fam : Presieve.FamilyOfElements F.obj S.arrows := fun {_} _ h ↦ False.elim h
  have hcompat : fam.Compatible := fun _ _ _ _ _ _ _ h₁ _ _ ↦ False.elim h₁
  have hex := hsh fam hcompat
  refine ⟨⟨hex.choose⟩, fun x ↦ hex.choose_spec.2 x fun _ _ h ↦ False.elim h⟩

instance subsingleton_sheaf_bot (F : Sheaf (frameTopology B) (Type u)) :
    Subsingleton (F.obj.obj (op (⊥ : B))) :=
  (unique_sheaf_bot F).instSubsingleton

/-- **Zorn #1:** Every covering sieve `S ∈ frameTopology B b` contains a pairwise disjoint
subset `D ⊆ B` of non-bottom elements with `sSup D = b`. -/
theorem exists_disjoint_cover {b : B} {S : Sieve b} (hS : S ∈ frameTopology B b) :
    ∃ D : Set B,
      (∀ v ∈ D, ∃ h : v ≤ b, S (homOfLE h)) ∧
      (∀ v ∈ D, v ≠ ⊥) ∧
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ⊓ v = ⊥) ∧
      sSup D = b := by
  let 𝒜 : Set (Set B) := Set.ofPred fun D ↦
    (∀ v ∈ D, ∃ h : v ≤ b, S (homOfLE h)) ∧
    (∀ v ∈ D, v ≠ ⊥) ∧
    (∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ⊓ v = ⊥)
  have hchain : ∀ c ⊆ 𝒜, IsChain (· ⊆ ·) c → ∃ ub ∈ 𝒜, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · rintro v ⟨D, hDc, hvD⟩
      exact (hc hDc).1 v hvD
    · rintro v ⟨D, hDc, hvD⟩
      exact (hc hDc).2.1 v hvD
    · rintro u ⟨D₁, hD₁, hu⟩ v ⟨D₂, hD₂, hv⟩ hne
      rcases hch.total hD₁ hD₂ with h12 | h21
      · exact (hc hD₂).2.2 u (h12 hu) v hv hne
      · exact (hc hD₁).2.2 u hu v (h21 hv) hne
  obtain ⟨D, hDmem, hDmax⟩ := zorn_subset 𝒜 hchain
  refine ⟨D, hDmem.1, hDmem.2.1, hDmem.2.2, ?_⟩
  apply le_antisymm
  · exact sSup_le fun v hv ↦ (hDmem.1 v hv).1
  · by_contra hnot
    set s := sSup D
    set c := b ⊓ sᶜ
    have hc_ne : c ≠ ⊥ := by
      intro hbot
      apply hnot
      calc b = (b ⊓ s) ⊔ c := by dsimp only [c]; rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        _ = b ⊓ s := by rw [hbot, sup_bot_eq]
        _ ≤ s := inf_le_right
    have hc_sup : c = ⨆ (v : B) (_ : ∃ h : v ≤ b, S (homOfLE h)), c ⊓ v := by
      calc c = c ⊓ b := (inf_eq_left.2 inf_le_left).symm
        _ = c ⊓ (⨆ (v : B) (_ : ∃ h : v ≤ b, S (homOfLE h)), v) := by rw [hS]
        _ = ⨆ (v : B) (_ : ∃ h : v ≤ b, S (homOfLE h)), c ⊓ v := by
            rw [inf_iSup_eq]
            congr 1; funext v
            rw [inf_iSup_eq]
    have hex : ∃ (v : B) (h : v ≤ b), S (homOfLE h) ∧ c ⊓ v ≠ ⊥ := by
      by_contra hall
      push Not at hall
      apply hc_ne
      rw [hc_sup]
      exact le_antisymm (iSup₂_le fun v ⟨hv, hvS⟩ ↦ by rw [hall v hv hvS]) bot_le
    obtain ⟨v, hvb, hvS, hcv_ne⟩ := hex
    set w := c ⊓ v
    have hwb : w ≤ b := inf_le_right.trans hvb
    have hwS : S (homOfLE hwb) := S.downward_closed hvS (homOfLE inf_le_right)
    have hw_disj : ∀ u ∈ D, w ⊓ u = ⊥ := fun u hu ↦ by
      apply le_antisymm _ bot_le
      calc w ⊓ u ≤ c ⊓ s := inf_le_inf inf_le_left (le_sSup hu)
        _ = (b ⊓ sᶜ) ⊓ s := rfl
        _ = b ⊓ (sᶜ ⊓ s) := inf_assoc _ _ _
        _ = b ⊓ ⊥ := by rw [compl_inf_eq_bot]
        _ = ⊥ := inf_bot_eq _
    have hw_not_mem : w ∉ D := fun hwD ↦ hcv_ne (by simpa using hw_disj w hwD)
    have hD'_mem : insert w D ∈ 𝒜 := by
      refine ⟨?_, ?_, ?_⟩
      · rintro u (rfl | huD)
        · exact ⟨hwb, hwS⟩
        · exact hDmem.1 u huD
      · rintro u (rfl | huD)
        · exact hcv_ne
        · exact hDmem.2.1 u huD
      · rintro u (rfl | huD) x (rfl | hxD) hne
        · exact (hne rfl).elim
        · exact hw_disj x hxD
        · rw [inf_comm]; exact hw_disj u huD
        · exact hDmem.2.2 u huD x hxD hne
    have hsub : insert w D ⊆ D := hDmax hD'_mem (Set.subset_insert w D)
    exact hw_not_mem (hsub (Set.mem_insert w D))

/-- Uniqueness of sections along any cover `D` with `sSup D = b`. -/
theorem ext_of_cover (F : Sheaf (frameTopology B) (Type u)) {b : B} {D : Set B}
    (hD_le : ∀ v ∈ D, v ≤ b) (hD_sup : sSup D = b)
    {t₁ t₂ : F.obj.obj (op b)}
    (heq : ∀ v (hv : v ∈ D),
      F.obj.map (homOfLE (hD_le v hv)).op t₁ = F.obj.map (homOfLE (hD_le v hv)).op t₂) :
    t₁ = t₂ := by
  let R : Presieve b := fun v _ ↦ v ∈ D
  let S : Sieve b := Sieve.generate R
  have hS : S ∈ frameTopology B b := by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · calc b = sSup D := hD_sup.symm
        _ ≤ ⨆ (v : B) (_ : ∃ h : v ≤ b, S (homOfLE h)), v := by
          refine sSup_le fun v hv ↦ ?_
          refine le_iSup₂_of_le v ⟨hD_le v hv, ?_⟩ le_rfl
          exact ⟨v, 𝟙 v, homOfLE (hD_le v hv), hv, Category.id_comp _⟩
  have hsh := (isSheaf_iff_isSheaf_of_type (frameTopology B) F.obj).1 F.property S hS
  apply hsh.isSeparatedFor.ext
  rintro w f ⟨v, g, k, hvD, rfl⟩
  have h1 : F.obj.map (g ≫ k).op t₁ = F.obj.map g.op (F.obj.map (homOfLE (hD_le v hvD)).op t₁) := by
    have hk : k = homOfLE (hD_le v hvD) := Subsingleton.elim _ _
    rw [hk, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]
  have h2 : F.obj.map (g ≫ k).op t₂ = F.obj.map g.op (F.obj.map (homOfLE (hD_le v hvD)).op t₂) := by
    have hk : k = homOfLE (hD_le v hvD) := Subsingleton.elim _ _
    rw [hk, op_comp, F.obj.map_comp, ConcreteCategory.comp_apply]
  rw [h1, h2, heq v hvD]

/-- Gluing along a pairwise disjoint cover requires no overlap compatibility since `F(⊥)` is a
subsingleton. -/
theorem gluing_of_disjoint_cover (F : Sheaf (frameTopology B) (Type u)) {b : B} {D : Set B}
    (hD_le : ∀ v ∈ D, v ≤ b)
    (hD_disj : ∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ⊓ v = ⊥)
    (hD_sup : sSup D = b)
    (x : ∀ v ∈ D, F.obj.obj (op v)) :
    ∃! t : F.obj.obj (op b),
      ∀ v (hv : v ∈ D), F.obj.map (homOfLE (hD_le v hv)).op t = x v hv := by
  let R : Presieve b := fun v _ ↦ v ∈ D
  let S : Sieve b := Sieve.generate R
  have hS : S ∈ frameTopology B b := by
    apply le_antisymm
    · exact iSup₂_le fun _ ⟨h, _⟩ ↦ h
    · calc b = sSup D := hD_sup.symm
        _ ≤ ⨆ (v : B) (_ : ∃ h : v ≤ b, S (homOfLE h)), v := by
          refine sSup_le fun v hv ↦ ?_
          refine le_iSup₂_of_le v ⟨hD_le v hv, ?_⟩ le_rfl
          exact ⟨v, 𝟙 v, homOfLE (hD_le v hv), hv, Category.id_comp _⟩
  have hsh := (isSheaf_iff_isSheaf_of_type (frameTopology B) F.obj).1 F.property S hS
  have hmem_ex : ∀ {w : B} {f : w ⟶ b}, S.arrows f → ∃ v ∈ D, w ≤ v := by
    rintro w f ⟨v, g, _, hvD, _⟩
    exact ⟨v, hvD, leOfHom g⟩
  let fam : Presieve.FamilyOfElements F.obj S.arrows := fun {w} f hf ↦
    let v := (hmem_ex hf).choose
    let hv := (hmem_ex hf).choose_spec.1
    let hwv := (hmem_ex hf).choose_spec.2
    F.obj.map (homOfLE hwv).op (x v hv)
  have hfam_eq : ∀ {w : B} (f : w ⟶ b) (hf : S.arrows f) (v : B) (hv : v ∈ D) (hwv : w ≤ v),
      fam f hf = F.obj.map (homOfLE hwv).op (x v hv) := by
    intro w f hf v hv hwv
    dsimp only [fam]
    set v' := (hmem_ex hf).choose
    set hv' := (hmem_ex hf).choose_spec.1
    set hwv' := (hmem_ex hf).choose_spec.2
    by_cases heqv : v' = v
    · subst heqv; rfl
    · have hwbot : w = ⊥ := by
        apply le_antisymm _ bot_le
        calc w ≤ v' ⊓ v := le_inf hwv' hwv
          _ = ⊥ := hD_disj v' hv' v hv heqv
      subst hwbot
      exact Subsingleton.elim _ _
  have hcompat : fam.Compatible := by
    intro w₁ w₂ z g₁ g₂ f₁ f₂ hf₁ hf₂ _
    obtain ⟨v₁, hv₁, hw₁v₁⟩ := hmem_ex hf₁
    obtain ⟨v₂, hv₂, hw₂v₂⟩ := hmem_ex hf₂
    rw [hfam_eq f₁ hf₁ v₁ hv₁ hw₁v₁, hfam_eq f₂ hf₂ v₂ hv₂ hw₂v₂]
    by_cases heqv : v₁ = v₂
    · subst heqv
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← F.obj.map_comp,
        ← F.obj.map_comp]
      exact congrArg (fun φ ↦ F.obj.map φ (x v₁ hv₁)) (Subsingleton.elim _ _)
    · have hzbot : z = ⊥ := by
        apply le_antisymm _ bot_le
        calc z ≤ v₁ ⊓ v₂ := le_inf ((leOfHom g₁).trans hw₁v₁) ((leOfHom g₂).trans hw₂v₂)
          _ = ⊥ := hD_disj v₁ hv₁ v₂ hv₂ heqv
      subst hzbot
      exact Subsingleton.elim _ _
  obtain ⟨t, ht, _⟩ := hsh fam hcompat
  refine ⟨t, fun v hv ↦ ?_, fun t' ht' ↦ ext_of_cover F hD_le hD_sup fun v hv ↦ by
    rw [ht' v hv]
    have hfv : S.arrows (homOfLE (hD_le v hv)) :=
      ⟨v, 𝟙 v, homOfLE (hD_le v hv), hv, Category.id_comp _⟩
    have h1 := ht (homOfLE (hD_le v hv)) hfv
    rw [hfam_eq _ hfv v hv le_rfl] at h1
    change F.obj.map (homOfLE (hD_le v hv)).op t = F.obj.map (𝟙 (op v)) (x v hv) at h1
    rw [F.obj.map_id] at h1
    exact h1.symm⟩
  · have hfv : S.arrows (homOfLE (hD_le v hv)) :=
      ⟨v, 𝟙 v, homOfLE (hD_le v hv), hv, Category.id_comp _⟩
    have h1 := ht (homOfLE (hD_le v hv)) hfv
    rw [hfam_eq _ hfv v hv le_rfl] at h1
    change F.obj.map (homOfLE (hD_le v hv)).op t = F.obj.map (𝟙 (op v)) (x v hv) at h1
    rw [F.obj.map_id] at h1
    exact h1

/-- Every locally surjective morphism in `Sheaf (frameTopology B) (Type u)` is objectwise
surjective at every `b : B`. -/
theorem surjective_app_of_isLocallySurjective {F G : Sheaf (frameTopology B) (Type u)}
    (f : F ⟶ G) [Sheaf.IsLocallySurjective f] (b : B) :
    Function.Surjective (f.hom.app (op b)) := by
  intro y
  have hloc : Presheaf.IsLocallySurjective (frameTopology B) f.hom :=
    (Sheaf.isLocallySurjective_sheafToPresheaf_map_iff f).1 ‹_›
  have hS : Presheaf.imageSieve f.hom y ∈ frameTopology B b :=
    hloc.imageSieve_mem y
  obtain ⟨D, hD_mem, -, hD_disj, hD_sup⟩ := exists_disjoint_cover hS
  have hD_le : ∀ v ∈ D, v ≤ b := fun v hv ↦ (hD_mem v hv).1
  have hex : ∀ v (hv : v ∈ D), ∃ x : F.obj.obj (op v),
      f.hom.app (op v) x = G.obj.map (homOfLE (hD_le v hv)).op y :=
    fun v hv ↦ (hD_mem v hv).2
  let xfam : ∀ v ∈ D, F.obj.obj (op v) := fun v hv ↦ (hex v hv).choose
  obtain ⟨t, ht, -⟩ := gluing_of_disjoint_cover F hD_le hD_disj hD_sup xfam
  refine ⟨t, ext_of_cover G hD_le hD_sup fun v hv ↦ ?_⟩
  have hnat := ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (hD_le v hv)).op) t
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
  rw [← hnat, ht v hv]
  exact (hex v hv).choose_spec

/-- Every epimorphism in `Sheaf (frameTopology B) (Type u)` is objectwise surjective at every
`b : B`. -/
theorem surjective_app_of_epi {F G : Sheaf (frameTopology B) (Type u)}
    (f : F ⟶ G) [Epi f] (b : B) :
    Function.Surjective (f.hom.app (op b)) := by
  have : Sheaf.IsLocallySurjective f := (Sheaf.isLocallySurjective_iff_epi' (A := Type u) f).2 ‹_›
  exact surjective_app_of_isLocallySurjective f b

/-- On `sShv B`, a covering sieve of strict simplicial lifts against ANY `i : K ⟶ L` in
`SSet.{u}` glues to a global strict lift at `b`. -/
theorem hasStrictLift_of_generalStrictLiftSieve {E D : sShv B} (p : E ⟶ D)
    {K L : SSet.{u}} (i : K ⟶ L) {b : B}
    (u : K ⟶ ((sShvToPSh B).obj E).obj (op b))
    (v : L ⟶ ((sShvToPSh B).obj D).obj (op b))
    (hS : generalStrictLiftSieve ((sShvToPSh B).map p) i u v ∈ frameTopology B b) :
    ∃ l : L ⟶ ((sShvToPSh B).obj E).obj (op b),
      i ≫ l = u ∧ l ≫ ((sShvToPSh B).map p).app (op b) = v := by
  obtain ⟨Dcov, hD_mem, -, hD_disj, hD_sup⟩ := exists_disjoint_cover hS
  have hD_le : ∀ w ∈ Dcov, w ≤ b := fun w hw ↦ (hD_mem w hw).1
  let lfam : ∀ w ∈ Dcov, L ⟶ ((sShvToPSh B).obj E).obj (op w) := fun w hw ↦ (hD_mem w hw).2.choose
  have hlfam₁ : ∀ w (hw : w ∈ Dcov),
      i ≫ lfam w hw = u ≫ ((sShvToPSh B).obj E).map (homOfLE (hD_le w hw)).op :=
    fun w hw ↦ (hD_mem w hw).2.choose_spec.1
  have hlfam₂ : ∀ w (hw : w ∈ Dcov),
      lfam w hw ≫ ((sShvToPSh B).map p).app (op w) =
        v ≫ ((sShvToPSh B).obj D).map (homOfLE (hD_le w hw)).op :=
    fun w hw ↦ (hD_mem w hw).2.choose_spec.2
  have hglue (m : SimplexCategoryᵒᵖ) (σ : L.obj m) :
      ∃! t : (E.obj m).obj.obj (op b),
        ∀ w (hw : w ∈ Dcov),
          (E.obj m).obj.map (homOfLE (hD_le w hw)).op t = (lfam w hw).app m σ :=
    gluing_of_disjoint_cover (E.obj m) hD_le hD_disj hD_sup fun w hw ↦ (lfam w hw).app m σ
  let l : L ⟶ ((sShvToPSh B).obj E).obj (op b) :=
    { app := fun m ↦ TypeCat.ofHom fun σ ↦ (hglue m σ).choose
      naturality := fun m₁ m₂ θ ↦ by
        apply ConcreteCategory.hom_ext; intro σ
        apply ext_of_cover (E.obj m₂) hD_le hD_sup
        intro w hw
        have hnatE := ConcreteCategory.congr_hom
          ((E.map θ).hom.naturality (homOfLE (hD_le w hw)).op) ((hglue m₁ σ).choose)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatE
        change (E.obj m₂).obj.map (homOfLE (hD_le w hw)).op ((hglue m₂ (L.map θ σ)).choose) =
          (E.obj m₂).obj.map (homOfLE (hD_le w hw)).op
            ((E.map θ).hom.app (op b) ((hglue m₁ σ).choose))
        rw [← hnatE, (hglue m₁ σ).choose_spec.1 w hw, (hglue m₂ (L.map θ σ)).choose_spec.1 w hw]
        exact ConcreteCategory.congr_hom ((lfam w hw).naturality θ) σ }
  refine ⟨l, ?_, ?_⟩
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
    apply ext_of_cover (E.obj m) hD_le hD_sup
    intro w hw
    change (E.obj m).obj.map (homOfLE (hD_le w hw)).op ((hglue m (i.app m σ)).choose) = _
    rw [(hglue m (i.app m σ)).choose_spec.1 w hw]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hlfam₁ w hw) m) σ
  · apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
    apply ext_of_cover (D.obj m) hD_le hD_sup
    intro w hw
    have hnatP := ConcreteCategory.congr_hom
      ((p.app m).hom.naturality (homOfLE (hD_le w hw)).op) ((hglue m σ).choose)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatP
    change (D.obj m).obj.map (homOfLE (hD_le w hw)).op
      ((p.app m).hom.app (op b) ((hglue m σ).choose)) = _
    rw [← hnatP, (hglue m σ).choose_spec.1 w hw]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hlfam₂ w hw) m) σ

/-- On `sShv B`, local simplicial boundary lifting is equivalent to being a pointwise trivial Kan
fibration (`SSet.modelCategoryQuillen.I.rlp` at every `b : B`). -/
theorem isPointwiseTrivialFibration_iff_hasLocalSimplicialLifts {E D : sShv B} (p : E ⟶ D) :
    (∀ b : B, SSet.modelCategoryQuillen.I.rlp (((sShvToPSh B).map p).app (op b))) ↔
      HasLocalSimplicialLifts (frameTopology B) ((sShvToPSh B).map p) := by
  constructor
  · intro hp b n u v hsq
    refine (frameTopology B).superset_covering ?_ ((frameTopology B).top_mem b)
    intro w g _
    have hrlp : HasLiftingProperty (SSet.boundary n).ι (((sShvToPSh B).map p).app (op w)) :=
      hp w _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
    have hcomm : CommSq (u ≫ ((sShvToPSh B).obj E).map g.op) (SSet.boundary n).ι
        (((sShvToPSh B).map p).app (op w)) (v ≫ ((sShvToPSh B).obj D).map g.op) :=
      ⟨by rw [Category.assoc, ((sShvToPSh B).map p).naturality g.op, ← Category.assoc, ← hsq,
            Category.assoc]⟩
    exact ⟨hcomm.lift, hcomm.fac_left, hcomm.fac_right⟩
  · intro hp b K L i hi
    rcases hi with ⟨n⟩
    refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
    have hS : generalStrictLiftSieve ((sShvToPSh B).map p) (SSet.boundary n).ι u v ∈
        frameTopology B b := hp b n u v hsq.w.symm
    obtain ⟨l, hl₁, hl₂⟩ := hasStrictLift_of_generalStrictLiftSieve p (SSet.boundary n).ι u v hS
    exact ⟨⟨l, hl₁, hl₂⟩⟩

/-- On `sShv B`, local horn lifting implies pointwise Kan fibration at every `b : B`. -/
theorem fibration_of_localHornLifts {E D : sShv B} (p : E ⟶ D)
    (h : ∀ (b : B) (n : ℕ) (k : Fin (n + 2))
      (u : (Λ[n + 1, k] : SSet.{u}) ⟶ ((sShvToPSh B).obj E).obj (op b))
      (v : (Δ[n + 1] : SSet.{u}) ⟶ ((sShvToPSh B).obj D).obj (op b)),
      (SSet.horn (n + 1) k).ι ≫ v = u ≫ ((sShvToPSh B).map p).app (op b) →
      generalStrictLiftSieve ((sShvToPSh B).map p) (SSet.horn (n + 1) k).ι u v ∈
        frameTopology B b) (b : B) :
    Fibration (((sShvToPSh B).map p).app (op b)) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro K L i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
  have hS := h b n k u v hsq.w.symm
  obtain ⟨l, hl₁, hl₂⟩ := hasStrictLift_of_generalStrictLiftSieve p (SSet.horn (n + 1) k).ι u v hS
  exact ⟨⟨l, hl₁, hl₂⟩⟩

end BooleanLocalToGlobal

/-! ### Section 2: Injective-local collapse on `sShv B` (Zorn #2) -/

section InjectiveLocalCollapse

variable {B : Type u} [CompleteBooleanAlgebra B]

/-- The only surjective monotone self-map of `Fin (n + 1)` is the identity. -/
private theorem monotone_surjective_eq_id {n : ℕ} (f : Fin (n + 1) →o Fin (n + 1))
    (hf : Function.Surjective f) : f = OrderHom.id := by
  have hbij : Function.Bijective f := Finite.surjective_iff_bijective.1 hf
  have hstrict : StrictMono f := f.monotone.strictMono_of_injective hbij.1
  have hle : ∀ (g : Fin (n + 1) →o Fin (n + 1)), StrictMono g → ∀ i : Fin (n + 1), i ≤ g i := by
    intro g hg i
    rcases i with ⟨k, hk⟩
    induction k with
    | zero => exact Fin.zero_le _
    | succ k ih =>
      have hk' : k < n + 1 := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (g ⟨k, hk'⟩).1 := ih hk'
      have h2 : (g ⟨k, hk'⟩).1 < (g ⟨k + 1, hk⟩).1 := hg (show (⟨k, hk'⟩ : Fin (n + 1)) < ⟨k + 1, hk⟩
        from Nat.lt_succ_self k)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)
  let e := Equiv.ofBijective f hbij
  have he_symm_strict : StrictMono e.symm := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have h1 : f (e.symm b) ≤ f (e.symm a) := f.monotone hnot
    change e (e.symm b) ≤ e (e.symm a) at h1
    rw [e.apply_symm_apply, e.apply_symm_apply] at h1
    exact not_lt_of_ge h1 hab
  let g_inv : Fin (n + 1) →o Fin (n + 1) := ⟨e.symm, he_symm_strict.monotone⟩
  ext i
  apply le_antisymm
  · have h3 : i ≤ g_inv i := hle g_inv he_symm_strict i
    have h4 : f i ≤ f (g_inv i) := f.monotone h3
    change f i ≤ e (e.symm i) at h4
    rwa [e.apply_symm_apply] at h4
  · exact hle f hstrict i

/-- Any monotone surjection `⦋m⦌ ↠ ⦋n⦌` admits a monotone section `⦋n⦌ ⟶ ⦋m⦌`. -/
private theorem exists_section_of_surjective {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (hφ : Function.Surjective φ.toOrderHom) :
    ∃ s : ⦋n⦌ ⟶ ⦋m⦌, s ≫ φ = 𝟙 ⦋n⦌ := by
  let sFun : Fin (n + 1) → Fin (m + 1) := fun i ↦ (hφ i).choose
  have hs_spec : ∀ i, φ.toOrderHom (sFun i) = i := fun i ↦ (hφ i).choose_spec
  have hs_mono : Monotone sFun := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have h1 : b ≤ a := by
      simpa only [hs_spec] using φ.toOrderHom.monotone hnot.le
    have heq : a = b := le_antisymm hab h1
    subst heq
    exact lt_irrefl _ hnot
  refine ⟨SimplexCategory.Hom.mk ⟨sFun, hs_mono⟩, ?_⟩
  ext i
  exact congrArg Fin.val (hs_spec i)

/-- For two distinct surjective monotone maps `φ₁ ≠ φ₂ : ⦋m⦌ ↠ ⦋n⦌`, one admits a monotone section
whose composite with the other is NOT surjective. -/
private theorem exists_section_not_surjective_of_ne {m n : ℕ} (φ₁ φ₂ : ⦋m⦌ ⟶ ⦋n⦌)
    (h₁ : Function.Surjective φ₁.toOrderHom)
    (hne : φ₁ ≠ φ₂) :
    ∃ s : ⦋n⦌ ⟶ ⦋m⦌,
      (s ≫ φ₁ = 𝟙 ⦋n⦌ ∧ ¬ Function.Surjective (s ≫ φ₂).toOrderHom) ∨
      (s ≫ φ₂ = 𝟙 ⦋n⦌ ∧ ¬ Function.Surjective (s ≫ φ₁).toOrderHom) := by
  have hex : ∃ j : Fin (m + 1), φ₁.toOrderHom j ≠ φ₂.toOrderHom j := by
    by_contra hall
    push Not at hall
    apply hne
    ext j
    exact congrArg Fin.val (hall j)
  obtain ⟨j, hj⟩ := hex
  classical
  let sFun : Fin (n + 1) → Fin (m + 1) := fun i ↦ if i = φ₁.toOrderHom j then j else (h₁ i).choose
  have hs_spec : ∀ i, φ₁.toOrderHom (sFun i) = i := fun i ↦ by
    dsimp only [sFun]
    split_ifs with hi
    · exact hi.symm
    · exact (h₁ i).choose_spec
  have hs_mono : Monotone sFun := by
    intro a b hab
    by_contra hnot
    push Not at hnot
    have h1 : b ≤ a := by
      simpa only [hs_spec] using φ₁.toOrderHom.monotone hnot.le
    have heq : a = b := le_antisymm hab h1
    subst heq
    exact lt_irrefl _ hnot
  let s : ⦋n⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk ⟨sFun, hs_mono⟩
  refine ⟨s, Or.inl ⟨?_, ?_⟩⟩
  · ext i; exact congrArg Fin.val (hs_spec i)
  · intro hsurj
    have hid := monotone_surjective_eq_id (s ≫ φ₂).toOrderHom hsurj
    have hval := congrArg (fun g : Fin (n + 1) →o Fin (n + 1) ↦ g (φ₁.toOrderHom j)) hid
    have hLHS : (s ≫ φ₂).toOrderHom (φ₁.toOrderHom j) = φ₂.toOrderHom j := by
      change φ₂.toOrderHom (sFun (φ₁.toOrderHom j)) = φ₂.toOrderHom j
      simp [sFun]
    rw [hLHS] at hval
    exact hj hval.symm

/-- Every non-surjective monotone map `⦋m⦌ ⟶ ⦋n⦌` factors through some `⦋k⦌` with `k < n`. -/
private theorem factor_of_not_surjective {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : ¬ Function.Surjective φ.toOrderHom) :
    ∃ (k : ℕ) (_ : k < n) (e : ⦋m⦌ ⟶ ⦋k⦌) (d : ⦋k⦌ ⟶ ⦋n⦌), e ≫ d = φ := by
  have hex : ∃ j : Fin (n + 1), ∀ x : Fin (m + 1), φ.toOrderHom x ≠ j := by
    by_contra hall
    simp only [not_exists, not_forall, not_ne_iff] at hall
    exact h hall
  obtain ⟨j, hj⟩ := hex
  cases n with
  | zero =>
    have h0 : φ.toOrderHom 0 = j := by rw [Fin.eq_zero (φ.toOrderHom 0), Fin.eq_zero j]
    exact (hj 0 h0).elim
  | succ k =>
    have hpre : ∀ x : Fin (m + 1), ∃ y : Fin (k + 1), j.succAbove y = φ.toOrderHom x :=
      fun x ↦ Fin.exists_succAbove_eq (hj x)
    let eFun : Fin (m + 1) → Fin (k + 1) := fun x ↦ (hpre x).choose
    have he_spec : ∀ x, j.succAbove (eFun x) = φ.toOrderHom x := fun x ↦ (hpre x).choose_spec
    have he_mono : Monotone eFun := by
      intro x₁ x₂ hx
      have h1 : j.succAbove (eFun x₁) ≤ j.succAbove (eFun x₂) := by
        rw [he_spec, he_spec]
        exact φ.toOrderHom.monotone hx
      exact (Fin.succAbove_le_succAbove_iff (p := j)).1 h1
    refine ⟨k, Nat.lt_succ_self k, SimplexCategory.Hom.mk ⟨eFun, he_mono⟩, SimplexCategory.δ j, ?_⟩
    ext x
    exact congrArg Fin.val (he_spec x)

/-- Helper structure for Zorn #2: a `J_B`-closed simplicial subobject `M ⊆ L` containing `Im(i)`
together with a compatible lift `ℓ : M ⟶ E`. -/
private structure PartialLift {K L E D : sShv B} (i : K ⟶ L) (p : E ⟶ D)
    (u : K ⟶ E) (v : L ⟶ D) where
  mem : ∀ (m : SimplexCategoryᵒᵖ) (b : B), Set ((L.obj m).obj.obj (op b))
  isSubpresheaf : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x},
    x ∈ mem m b₂ → (L.obj m).obj.map (homOfLE h).op x ∈ mem m b₁
  isSimplicial : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x},
    x ∈ mem m₁ b → (L.map θ).hom.app (op b) x ∈ mem m₂ b
  isClosed : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)} {S : Sieve b},
    S ∈ frameTopology B b →
    (∀ {a : B} (h : a ≤ b), S (homOfLE h) →
      (L.obj m).obj.map (homOfLE h).op x ∈ mem m a) →
    x ∈ mem m b
  contains_im : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
    (i.app m).hom.app (op b) y ∈ mem m b
  lift : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)},
    x ∈ mem m b → (E.obj m).obj.obj (op b)
  lift_res : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x} (hx : x ∈ mem m b₂),
    (E.obj m).obj.map (homOfLE h).op (lift hx) = lift (isSubpresheaf h hx)
  lift_map : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x} (hx : x ∈ mem m₁ b),
    (E.map θ).hom.app (op b) (lift hx) = lift (isSimplicial θ hx)
  lift_comm_left : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
    lift (contains_im y) = (u.app m).hom.app (op b) y
  lift_comm_right : ∀ {m} {b : B} {x} (hx : x ∈ mem m b),
    (p.app m).hom.app (op b) (lift hx) = (v.app m).hom.app (op b) x

private theorem PartialLift.ext {K L E D : sShv B} {i : K ⟶ L} {p : E ⟶ D}
    {u : K ⟶ E} {v : L ⟶ D} {P₁ P₂ : PartialLift i p u v}
    (hmem : P₁.mem = P₂.mem)
    (hlift : ∀ m b x (hx₁ : x ∈ P₁.mem m b) (hx₂ : x ∈ P₂.mem m b), P₁.lift hx₁ = P₂.lift hx₂) :
    P₁ = P₂ := by
  cases P₁; cases P₂
  simp only at hmem
  subst hmem
  congr
  funext m b x hx
  exact hlift m b x hx hx

private instance {K L E D : sShv B} {i : K ⟶ L} {p : E ⟶ D} {u : K ⟶ E} {v : L ⟶ D} :
    PartialOrder (PartialLift i p u v) where
  le P₁ P₂ :=
    (∀ m b x, x ∈ P₁.mem m b → x ∈ P₂.mem m b) ∧
    (∀ m b x (hx₁ : x ∈ P₁.mem m b) (hx₂ : x ∈ P₂.mem m b), P₂.lift hx₂ = P₁.lift hx₁)
  le_refl _ := ⟨fun _ _ _ h ↦ h, fun _ _ _ _ _ ↦ rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun m b x hx ↦ h₂.1 m b x (h₁.1 m b x hx),
     fun m b x hx₁ hx₃ ↦ (h₂.2 m b x (h₁.1 m b x hx₁) hx₃).trans (h₁.2 m b x hx₁ _)⟩
  le_antisymm P₁ P₂ h₁ h₂ := PartialLift.ext
    (by funext m b; ext x; exact ⟨h₁.1 m b x, h₂.1 m b x⟩)
    (fun m b x hx₁ hx₂ ↦ (h₁.2 m b x hx₁ hx₂).symm)

/-- Sheaf closure of any pre-partial lift on `L` into a `J_B`-closed `PartialLift` agreeing with
`lift₀` on `mem₀`. -/
private theorem exists_sheafClosePartial {K L E D : sShv B} {i : K ⟶ L} {p : E ⟶ D}
    {u : K ⟶ E} {v : L ⟶ D}
    (mem₀ : ∀ (m : SimplexCategoryᵒᵖ) (b : B), Set ((L.obj m).obj.obj (op b)))
    (isSub₀ : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x},
      x ∈ mem₀ m b₂ → (L.obj m).obj.map (homOfLE h).op x ∈ mem₀ m b₁)
    (isSimp₀ : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x},
      x ∈ mem₀ m₁ b → (L.map θ).hom.app (op b) x ∈ mem₀ m₂ b)
    (cont₀ : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
      (i.app m).hom.app (op b) y ∈ mem₀ m b)
    (lift₀ : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)},
      x ∈ mem₀ m b → (E.obj m).obj.obj (op b))
    (res₀ : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x} (hx : x ∈ mem₀ m b₂),
      (E.obj m).obj.map (homOfLE h).op (lift₀ hx) = lift₀ (isSub₀ h hx))
    (map₀ : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x} (hx : x ∈ mem₀ m₁ b),
      (E.map θ).hom.app (op b) (lift₀ hx) = lift₀ (isSimp₀ θ hx))
    (left₀ : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
      lift₀ (cont₀ y) = (u.app m).hom.app (op b) y)
    (right₀ : ∀ {m} {b : B} {x} (hx : x ∈ mem₀ m b),
      (p.app m).hom.app (op b) (lift₀ hx) = (v.app m).hom.app (op b) x) :
    ∃ P : PartialLift i p u v,
      (∀ m b x, x ∈ mem₀ m b → x ∈ P.mem m b) ∧
      (∀ m b x (hx₀ : x ∈ mem₀ m b) (hx : x ∈ P.mem m b), P.lift hx = lift₀ hx₀) := by
  let memSieve (m : SimplexCategoryᵒᵖ) (b : B) (x : (L.obj m).obj.obj (op b)) : Sieve b :=
    { arrows := fun a h ↦ (L.obj m).obj.map h.op x ∈ mem₀ m a
      downward_closed := fun {a₁ a₂} {h} hx k ↦ by
        have hcomp : (L.obj m).obj.map (k ≫ h).op x =
            (L.obj m).obj.map k.op ((L.obj m).obj.map h.op x) := by
          rw [op_comp, (L.obj m).obj.map_comp, ConcreteCategory.comp_apply]
        rw [hcomp]
        exact isSub₀ (leOfHom k) hx }
  let memCl (m : SimplexCategoryᵒᵖ) (b : B) : Set ((L.obj m).obj.obj (op b)) :=
    Set.ofPred fun x ↦ memSieve m b x ∈ frameTopology B b
  have hsubCl : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x},
      x ∈ memCl m b₂ → (L.obj m).obj.map (homOfLE h).op x ∈ memCl m b₁ := by
    intro m b₁ b₂ h x hx
    have hpb := (frameTopology B).pullback_stable (homOfLE h) hx
    refine (frameTopology B).superset_covering ?_ hpb
    intro a k hk
    change (L.obj m).obj.map k.op ((L.obj m).obj.map (homOfLE h).op x) ∈ mem₀ m a
    rw [← ConcreteCategory.comp_apply, ← (L.obj m).obj.map_comp]
    exact hk
  have hsimpCl : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x},
      x ∈ memCl m₁ b → (L.map θ).hom.app (op b) x ∈ memCl m₂ b := by
    intro m₁ m₂ θ b x hx
    refine (frameTopology B).superset_covering ?_ hx
    intro a h ha
    have hnat := ConcreteCategory.congr_hom ((L.map θ).hom.naturality h.op) x
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change (L.obj m₂).obj.map h.op ((L.map θ).hom.app (op b) x) ∈ mem₀ m₂ a
    rw [← hnat]
    exact isSimp₀ θ ha
  have hclosedCl : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)} {S : Sieve b},
      S ∈ frameTopology B b →
      (∀ {a : B} (h : a ≤ b), S (homOfLE h) →
        (L.obj m).obj.map (homOfLE h).op x ∈ memCl m a) →
      x ∈ memCl m b := by
    intro m b x S hS hcov
    refine (frameTopology B).transitive hS _ fun a h ha ↦ ?_
    refine (frameTopology B).superset_covering ?_ (hcov (leOfHom h) ha)
    intro w k hk
    change (L.obj m).obj.map (k ≫ h).op x ∈ mem₀ m w
    rw [op_comp, (L.obj m).obj.map_comp, ConcreteCategory.comp_apply]
    exact hk
  have hcontCl : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
      (i.app m).hom.app (op b) y ∈ memCl m b := by
    intro m b y
    refine (frameTopology B).superset_covering ?_ ((frameTopology B).top_mem b)
    intro a h _
    have hnat := ConcreteCategory.congr_hom ((i.app m).hom.naturality h.op) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
    change (L.obj m).obj.map h.op ((i.app m).hom.app (op b) y) ∈ mem₀ m a
    rw [← hnat]
    exact cont₀ _
  have hgen {m : SimplexCategoryᵒᵖ} {b : B} {x₁ x₂ : (L.obj m).obj.obj (op b)}
      (h₁ : x₁ ∈ mem₀ m b) (h₂ : x₂ ∈ mem₀ m b) (heq : x₁ = x₂) :
      lift₀ h₁ = lift₀ h₂ := by
    subst heq; rfl
  have hglue (m : SimplexCategoryᵒᵖ) (b : B) (x : (L.obj m).obj.obj (op b)) (hx : x ∈ memCl m b) :
      ∃! t : (E.obj m).obj.obj (op b),
        ∀ (a : B) (h : a ≤ b) (ha : (L.obj m).obj.map (homOfLE h).op x ∈ mem₀ m a),
          (E.obj m).obj.map (homOfLE h).op t = lift₀ ha := by
    obtain ⟨Dcov, hD_mem, -, hD_disj, hD_sup⟩ := exists_disjoint_cover hx
    have hD_le : ∀ w ∈ Dcov, w ≤ b := fun w hw ↦ (hD_mem w hw).1
    have hD_in : ∀ w (hw : w ∈ Dcov), (L.obj m).obj.map (homOfLE (hD_le w hw)).op x ∈ mem₀ m w :=
      fun w hw ↦ (hD_mem w hw).2
    obtain ⟨t, ht, -⟩ := gluing_of_disjoint_cover (E.obj m) hD_le hD_disj hD_sup
      fun w hw ↦ lift₀ (hD_in w hw)
    refine ⟨t, fun a hab ha ↦ ?_, fun t' ht' ↦ ext_of_cover (E.obj m) hD_le hD_sup fun w hw ↦ by
      rw [ht' w (hD_le w hw) (hD_in w hw), ht w hw]⟩
    let D' : Set B := Set.image (fun w ↦ a ⊓ w) Dcov
    have hD'_le : ∀ z ∈ D', z ≤ a := by rintro _ ⟨w, _, rfl⟩; exact inf_le_left
    have hD'_sup : sSup D' = a := by
      calc sSup D' = ⨆ w : Dcov, a ⊓ w.1 := by rw [sSup_image, iSup_subtype']
        _ = a ⊓ ⨆ w : Dcov, w.1 := (inf_iSup_eq _ _).symm
        _ = a ⊓ sSup Dcov := by rw [sSup_eq_iSup']
        _ = a := by rw [hD_sup, inf_eq_left.2 hab]
    apply ext_of_cover (E.obj m) hD'_le hD'_sup
    rintro z ⟨w, hw, rfl⟩
    have h1 : (E.obj m).obj.map (homOfLE inf_le_left).op
        ((E.obj m).obj.map (homOfLE hab).op t) =
        (E.obj m).obj.map (homOfLE inf_le_right).op
          ((E.obj m).obj.map (homOfLE (hD_le w hw)).op t) := by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        ← (E.obj m).obj.map_comp, ← (E.obj m).obj.map_comp]
      exact congrArg (fun φ ↦ (E.obj m).obj.map φ t) (Subsingleton.elim _ _)
    rw [h1, ht w hw, res₀ inf_le_right (hD_in w hw), res₀ inf_le_left ha]
    apply hgen
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← (L.obj m).obj.map_comp, ← (L.obj m).obj.map_comp]
    exact congrArg (fun φ ↦ (L.obj m).obj.map φ x) (Subsingleton.elim _ _)
  let P : PartialLift i p u v :=
    { mem := memCl
      isSubpresheaf := hsubCl
      isSimplicial := hsimpCl
      isClosed := hclosedCl
      contains_im := hcontCl
      lift := fun {m b x} hx ↦ (hglue m b x hx).choose
      lift_res := fun {m b₁ b₂} h {x} hx ↦ by
        apply (hglue m b₁ _ (hsubCl h hx)).choose_spec.2
        intro a ha₁ ha
        have ha' : (L.obj m).obj.map (homOfLE (ha₁.trans h)).op x ∈ mem₀ m a := by
          have heq : (L.obj m).obj.map (homOfLE (ha₁.trans h)).op x =
              (L.obj m).obj.map (homOfLE ha₁).op ((L.obj m).obj.map (homOfLE h).op x) := by
            rw [← ConcreteCategory.comp_apply, ← (L.obj m).obj.map_comp]; rfl
          rwa [heq]
        have hcomp : (E.obj m).obj.map (homOfLE ha₁).op
            ((E.obj m).obj.map (homOfLE h).op ((hglue m b₂ x hx).choose)) =
            (E.obj m).obj.map (homOfLE (ha₁.trans h)).op ((hglue m b₂ x hx).choose) := by
          rw [← ConcreteCategory.comp_apply, ← (E.obj m).obj.map_comp]; rfl
        rw [hcomp, (hglue m b₂ x hx).choose_spec.1 a (ha₁.trans h) ha']
        exact hgen _ _ (by rw [← ConcreteCategory.comp_apply, ← (L.obj m).obj.map_comp]; rfl)
      lift_map := fun {m₁ m₂} θ {b x} hx ↦ by
        apply (hglue m₂ b _ (hsimpCl θ hx)).choose_spec.2
        intro a hab ha
        obtain ⟨Dcov, hD_mem, -, -, hD_sup⟩ := exists_disjoint_cover hx
        have hD_le : ∀ w ∈ Dcov, w ≤ b := fun w hw ↦ (hD_mem w hw).1
        have hD_in : ∀ w (hw : w ∈ Dcov),
            (L.obj m₁).obj.map (homOfLE (hD_le w hw)).op x ∈ mem₀ m₁ w :=
          fun w hw ↦ (hD_mem w hw).2
        let D' : Set B := Set.image (fun w ↦ a ⊓ w) Dcov
        have hD'_le : ∀ z ∈ D', z ≤ a := by rintro _ ⟨w, _, rfl⟩; exact inf_le_left
        have hD'_sup : sSup D' = a := by
          calc sSup D' = ⨆ w : Dcov, a ⊓ w.1 := by rw [sSup_image, iSup_subtype']
            _ = a ⊓ ⨆ w : Dcov, w.1 := (inf_iSup_eq _ _).symm
            _ = a ⊓ sSup Dcov := by rw [sSup_eq_iSup']
            _ = a := by rw [hD_sup, inf_eq_left.2 hab]
        apply ext_of_cover (E.obj m₂) hD'_le hD'_sup
        rintro z ⟨w, hw, rfl⟩
        have hnatE := ConcreteCategory.congr_hom
          ((E.map θ).hom.naturality (homOfLE ((inf_le_left (b := w)).trans hab)).op)
          ((hglue m₁ b x hx).choose)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatE
        have hLHS : (E.obj m₂).obj.map (homOfLE (inf_le_left (b := w))).op
            ((E.obj m₂).obj.map (homOfLE hab).op
              ((E.map θ).hom.app (op b) ((hglue m₁ b x hx).choose))) =
            (E.map θ).hom.app (op (a ⊓ w))
              ((E.obj m₁).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op
                ((hglue m₁ b x hx).choose)) := by
          rw [← ConcreteCategory.comp_apply, ← (E.obj m₂).obj.map_comp]
          exact hnatE.symm
        rw [hLHS]
        have hzx : (L.obj m₁).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op x ∈
            mem₀ m₁ (a ⊓ w) := by
          have heq : (L.obj m₁).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op x =
              (L.obj m₁).obj.map (homOfLE (inf_le_right (a := a))).op
                ((L.obj m₁).obj.map (homOfLE (hD_le w hw)).op x) := by
            rw [← ConcreteCategory.comp_apply, ← (L.obj m₁).obj.map_comp]; rfl
          rw [heq]
          exact isSub₀ (inf_le_right (a := a)) (hD_in w hw)
        rw [(hglue m₁ b x hx).choose_spec.1 (a ⊓ w) ((inf_le_left (b := w)).trans hab) hzx,
          map₀ θ hzx, res₀ (inf_le_left (b := w)) ha]
        apply hgen
        have hnatL := ConcreteCategory.congr_hom
          ((L.map θ).hom.naturality (homOfLE ((inf_le_left (b := w)).trans hab)).op) x
        change (L.map θ).hom.app (op (a ⊓ w))
            ((L.obj m₁).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op x) =
          (L.obj m₂).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op
            ((L.map θ).hom.app (op b) x) at hnatL
        rw [hnatL]
        have hcomp : (L.obj m₂).obj.map (homOfLE (inf_le_left (b := w))).op
            ((L.obj m₂).obj.map (homOfLE hab).op ((L.map θ).hom.app (op b) x)) =
            (L.obj m₂).obj.map (homOfLE ((inf_le_left (b := w)).trans hab)).op
              ((L.map θ).hom.app (op b) x) := by
          rw [← ConcreteCategory.comp_apply, ← (L.obj m₂).obj.map_comp]; rfl
        exact hcomp.symm
      lift_comm_left := fun {m b} y ↦ by
        have hy : (L.obj m).obj.map (homOfLE (le_refl b)).op ((i.app m).hom.app (op b) y) ∈
            mem₀ m b := by
          change (L.obj m).obj.map (𝟙 (op b)) ((i.app m).hom.app (op b) y) ∈ mem₀ m b
          rw [(L.obj m).obj.map_id]
          exact cont₀ y
        have h1 := (hglue m b _ (hcontCl y)).choose_spec.1 b le_rfl hy
        change (E.obj m).obj.map (𝟙 (op b)) _ = _ at h1
        rw [(E.obj m).obj.map_id] at h1
        change (hglue m b _ (hcontCl y)).choose = lift₀ hy at h1
        rw [h1, ← left₀ y]
        apply hgen
        change (L.obj m).obj.map (𝟙 (op b)) _ = _
        rw [(L.obj m).obj.map_id]
        rfl
      lift_comm_right := fun {m b x} hx ↦ by
        obtain ⟨Dcov, hD_mem, -, -, hD_sup⟩ := exists_disjoint_cover hx
        have hD_le : ∀ w ∈ Dcov, w ≤ b := fun w hw ↦ (hD_mem w hw).1
        have hD_in : ∀ w (hw : w ∈ Dcov),
            (L.obj m).obj.map (homOfLE (hD_le w hw)).op x ∈ mem₀ m w :=
          fun w hw ↦ (hD_mem w hw).2
        apply ext_of_cover (D.obj m) hD_le hD_sup
        intro w hw
        have hnatP := ConcreteCategory.congr_hom
          ((p.app m).hom.naturality (homOfLE (hD_le w hw)).op) ((hglue m b x hx).choose)
        have hnatV := ConcreteCategory.congr_hom
          ((v.app m).hom.naturality (homOfLE (hD_le w hw)).op) x
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatP hnatV
        rw [← hnatP, ← hnatV, (hglue m b x hx).choose_spec.1 w (hD_le w hw) (hD_in w hw),
          right₀ (hD_in w hw)] }
  refine ⟨P, fun m b x hx₀ ↦ ?_, fun m b x hx₀ hx ↦ ?_⟩
  · refine (frameTopology B).superset_covering ?_ ((frameTopology B).top_mem b)
    intro a h _
    exact isSub₀ (leOfHom h) hx₀
  · have hx' : (L.obj m).obj.map (homOfLE (le_refl b)).op x ∈ mem₀ m b := by
      change (L.obj m).obj.map (𝟙 (op b)) x ∈ mem₀ m b
      rw [(L.obj m).obj.map_id]
      exact hx₀
    have h1 := (hglue m b x hx).choose_spec.1 b le_rfl hx'
    change (E.obj m).obj.map (𝟙 (op b)) (P.lift hx) = lift₀ hx' at h1
    rw [(E.obj m).obj.map_id] at h1
    change P.lift hx = lift₀ hx' at h1
    rw [h1]
    apply hgen
    change (L.obj m).obj.map (𝟙 (op b)) x = x
    rw [(L.obj m).obj.map_id]
    rfl

/-- **Zorn #2 (Injective-local collapse on `sShv B`):** Every pointwise trivial Kan fibration in
`sShv B` has the right lifting property against every monomorphism in `sShv B`. -/
theorem rlp_mono_of_pointwise_trivialFibration {K L E D : sShv B}
    (i : K ⟶ L) [Mono i] (p : E ⟶ D)
    (hp : ∀ b : B, SSet.modelCategoryQuillen.I.rlp (((sShvToPSh B).map p).app (op b))) :
    HasLiftingProperty i p := by
  refine ⟨fun {u v} hsq ↦ ⟨?_⟩⟩
  have hMonoPSh : Mono ((sShvToPSh B).map i) := inferInstance
  have hInj : ∀ (m : SimplexCategoryᵒᵖ) (b : B),
      Function.Injective ((i.app m).hom.app (op b)) := fun m b ↦ by
    have : Mono ((((sShvToPSh B).map i).app (op b)).app m) := inferInstance
    exact (mono_iff_injective _).1 this
  -- Base element P₀: sheaf closure of Im(i)
  have hP₀_ex : ∃ P₀ : PartialLift i p u v, True := by
    let mem₀ (m : SimplexCategoryᵒᵖ) (b : B) : Set ((L.obj m).obj.obj (op b)) :=
      Set.range ((i.app m).hom.app (op b))
    have hsub₀ : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x},
        x ∈ mem₀ m b₂ → (L.obj m).obj.map (homOfLE h).op x ∈ mem₀ m b₁ := by
      rintro m b₁ b₂ h _ ⟨y, rfl⟩
      have hnat := ConcreteCategory.congr_hom ((i.app m).hom.naturality (homOfLE h).op) y
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
      exact ⟨(K.obj m).obj.map (homOfLE h).op y, hnat⟩
    have hsimp₀ : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x},
        x ∈ mem₀ m₁ b → (L.map θ).hom.app (op b) x ∈ mem₀ m₂ b := by
      rintro m₁ m₂ θ b _ ⟨y, rfl⟩
      have hnat := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (i.naturality θ)) (op b)) y
      change (i.app m₂).hom.app (op b) ((K.map θ).hom.app (op b) y) =
        (L.map θ).hom.app (op b) ((i.app m₁).hom.app (op b) y) at hnat
      exact ⟨(K.map θ).hom.app (op b) y, hnat⟩
    let lift₀ : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)},
        x ∈ mem₀ m b → (E.obj m).obj.obj (op b) :=
      fun {m b _} hx ↦ (u.app m).hom.app (op b) hx.choose
    have hlift₀_eq : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)} (y : (K.obj m).obj.obj (op b))
        (hxy : (i.app m).hom.app (op b) y = x) (hx : x ∈ mem₀ m b),
        lift₀ hx = (u.app m).hom.app (op b) y := fun {m b x} y hxy hx ↦ by
      dsimp only [lift₀]
      rw [hInj m b (hx.choose_spec.trans hxy.symm)]
    obtain ⟨P₀, -, -⟩ := exists_sheafClosePartial (i := i) (p := p) (u := u) (v := v)
      mem₀ hsub₀ hsimp₀ (fun y ↦ ⟨y, rfl⟩) lift₀
      (fun {m b₁ b₂} h {x} hx ↦ by
        have ⟨y, hy⟩ := hx
        rw [hlift₀_eq y hy hx]
        have hnatK := ConcreteCategory.congr_hom ((i.app m).hom.naturality (homOfLE h).op) y
        have hnatU := ConcreteCategory.congr_hom ((u.app m).hom.naturality (homOfLE h).op) y
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatK hnatU
        rw [← hnatU]
        exact (hlift₀_eq ((K.obj m).obj.map (homOfLE h).op y) (by rw [hnatK, hy]) (hsub₀ h hx)).symm)
      (fun {m₁ m₂} θ {b x} hx ↦ by
        have ⟨y, hy⟩ := hx
        rw [hlift₀_eq y hy hx]
        have hnatI := ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (i.naturality θ)) (op b)) y
        have hnatU := ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (u.naturality θ)) (op b)) y
        change (i.app m₂).hom.app (op b) ((K.map θ).hom.app (op b) y) =
          (L.map θ).hom.app (op b) ((i.app m₁).hom.app (op b) y) at hnatI
        change (u.app m₂).hom.app (op b) ((K.map θ).hom.app (op b) y) =
          (E.map θ).hom.app (op b) ((u.app m₁).hom.app (op b) y) at hnatU
        rw [← hnatU]
        exact (hlift₀_eq ((K.map θ).hom.app (op b) y) (by rw [hnatI, hy]) (hsimp₀ θ hx)).symm)
      (fun y ↦ hlift₀_eq y rfl _)
      (fun {m b x} hx ↦ by
        have ⟨y, hy⟩ := hx
        rw [hlift₀_eq y hy hx, ← hy]
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (NatTrans.congr_app hsq.w m)) (op b)) y)
    exact ⟨P₀, trivial⟩
  obtain ⟨P₀, -⟩ := hP₀_ex
  -- Apply Zorn's Lemma to PartialLift
  have hchain : ∀ c : Set (PartialLift i p u v), IsChain (· ≤ ·) c → ∃ ub, ∀ P ∈ c, P ≤ ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · let mem₀ (m : SimplexCategoryᵒᵖ) (b : B) : Set ((L.obj m).obj.obj (op b)) :=
        Set.ofPred fun x ↦ ∃ P ∈ c, x ∈ P.mem m b
      have hsub₀ : ∀ {m} {b₁ b₂ : B} (h : b₁ ≤ b₂) {x},
          x ∈ mem₀ m b₂ → (L.obj m).obj.map (homOfLE h).op x ∈ mem₀ m b₁ := by
        rintro m b₁ b₂ h x ⟨P, hPc, hxP⟩
        exact ⟨P, hPc, P.isSubpresheaf h hxP⟩
      have hsimp₀ : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {b} {x},
          x ∈ mem₀ m₁ b → (L.map θ).hom.app (op b) x ∈ mem₀ m₂ b := by
        rintro m₁ m₂ θ b x ⟨P, hPc, hxP⟩
        exact ⟨P, hPc, P.isSimplicial θ hxP⟩
      have hcont₀ : ∀ {m} {b : B} (y : (K.obj m).obj.obj (op b)),
          (i.app m).hom.app (op b) y ∈ mem₀ m b := fun y ↦
        ⟨hne.some, hne.some_mem, hne.some.contains_im y⟩
      let lift₀ : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)},
          x ∈ mem₀ m b → (E.obj m).obj.obj (op b) :=
        fun hx ↦ hx.choose.lift hx.choose_spec.2
      have hlift₀_eq : ∀ {m} {b : B} {x : (L.obj m).obj.obj (op b)} (P : PartialLift i p u v)
          (hPc : P ∈ c) (hxP : x ∈ P.mem m b) (hx : x ∈ mem₀ m b),
          lift₀ hx = P.lift hxP := by
        intro m b x P hPc hxP hx
        dsimp only [lift₀]
        set Q := hx.choose
        set hQc := hx.choose_spec.1
        set hxQ := hx.choose_spec.2
        rcases hc.total hQc hPc with hQP | hPQ
        · exact (hQP.2 m b x hxQ hxP).symm
        · exact hPQ.2 m b x hxP hxQ
      obtain ⟨ub, hub_mem, hub_lift⟩ := exists_sheafClosePartial (i := i) (p := p) (u := u) (v := v)
        mem₀ hsub₀ hsimp₀ hcont₀ lift₀
        (fun {m b₁ b₂} h {x} hx ↦ by
          have ⟨P, hPc, hxP⟩ := hx
          rw [hlift₀_eq P hPc hxP hx, hlift₀_eq P hPc (P.isSubpresheaf h hxP) (hsub₀ h hx),
            P.lift_res h hxP])
        (fun {m₁ m₂} θ {b x} hx ↦ by
          have ⟨P, hPc, hxP⟩ := hx
          rw [hlift₀_eq P hPc hxP hx, hlift₀_eq P hPc (P.isSimplicial θ hxP) (hsimp₀ θ hx),
            P.lift_map θ hxP])
        (fun {m b} y ↦ by
          rw [hlift₀_eq hne.some hne.some_mem (hne.some.contains_im y) (hcont₀ y),
            hne.some.lift_comm_left y])
        (fun {m b x} hx ↦ by
          have ⟨P, hPc, hxP⟩ := hx
          rw [hlift₀_eq P hPc hxP hx, P.lift_comm_right hxP])
      refine ⟨ub, fun P hPc ↦ ⟨fun m b x hxP ↦ hub_mem m b x ⟨P, hPc, hxP⟩,
        fun m b x hxP hxub ↦ (hub_lift m b x ⟨P, hPc, hxP⟩ hxub).trans
          (hlift₀_eq P hPc hxP ⟨P, hPc, hxP⟩)⟩⟩
    · refine ⟨P₀, fun P hPc ↦ False.elim (hne ⟨P, hPc⟩)⟩
  obtain ⟨P, hPmax⟩ := zorn_le hchain
  -- Show P covers all of L
  have hall : ∀ (n : ℕ) (b : B) (x : (L.obj (op ⦋n⦌)).obj.obj (op b)), x ∈ P.mem (op ⦋n⦌) b := by
    by_contra hnot
    push Not at hnot
    classical
    let n := Nat.find hnot
    have hn_ex : ∃ (b : B) (x : (L.obj (op ⦋n⦌)).obj.obj (op b)), x ∉ P.mem (op ⦋n⦌) b :=
      Nat.find_spec hnot
    have hn_min : ∀ k < n, ∀ (b : B) (x : (L.obj (op ⦋k⦌)).obj.obj (op b)),
        x ∈ P.mem (op ⦋k⦌) b := fun k hk b x ↦ by
      by_contra hxk
      exact Nat.find_min hnot hk ⟨b, x, hxk⟩
    obtain ⟨b, x, hxb⟩ := hn_ex
    let a₀ : B := ⨆ (a : B) (_ : ∃ h : a ≤ b,
      (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op x ∈ P.mem (op ⦋n⦌) a), a
    have ha₀_not_ge : ¬ (b ≤ a₀) := by
      intro hba
      apply hxb
      let S : Sieve b :=
        { arrows := fun a h ↦ (L.obj (op ⦋n⦌)).obj.map h.op x ∈ P.mem (op ⦋n⦌) a
          downward_closed := fun {a₁ a₂} {h} ha k ↦ by
            have hcomp : (L.obj (op ⦋n⦌)).obj.map (k ≫ h).op x =
                (L.obj (op ⦋n⦌)).obj.map k.op ((L.obj (op ⦋n⦌)).obj.map h.op x) := by
              rw [op_comp, (L.obj (op ⦋n⦌)).obj.map_comp, ConcreteCategory.comp_apply]
            rw [hcomp]
            exact P.isSubpresheaf (leOfHom k) ha }
      have hS : S ∈ frameTopology B b :=
        le_antisymm (iSup₂_le fun _ ⟨h, _⟩ ↦ h) hba
      exact P.isClosed hS fun h ha ↦ ha
    let c : B := b ⊓ a₀ᶜ
    have hc_le_b : c ≤ b := inf_le_left
    have hc_ne : c ≠ ⊥ := by
      intro hbot
      apply ha₀_not_ge
      calc b = (b ⊓ a₀) ⊔ c := by dsimp only [c]; rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
        _ = b ⊓ a₀ := by rw [hbot, sup_bot_eq]
        _ ≤ a₀ := inf_le_right
    let y : (L.obj (op ⦋n⦌)).obj.obj (op c) :=
      (L.obj (op ⦋n⦌)).obj.map (homOfLE hc_le_b).op x
    have hy_not_mem : ∀ {a : B} (h : a ≤ c), a ≠ ⊥ →
        (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y ∉ P.mem (op ⦋n⦌) a := by
      intro a hac ha_ne hyin
      have hxa : (L.obj (op ⦋n⦌)).obj.map (homOfLE (hac.trans hc_le_b)).op x ∈ P.mem (op ⦋n⦌) a := by
        have heq : (L.obj (op ⦋n⦌)).obj.map (homOfLE (hac.trans hc_le_b)).op x =
            (L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y := by
          dsimp only [y]
          rw [← ConcreteCategory.comp_apply, ← (L.obj (op ⦋n⦌)).obj.map_comp]; rfl
        rwa [heq]
      have ha_le_a₀ : a ≤ a₀ := le_iSup₂_of_le a ⟨hac.trans hc_le_b, hxa⟩ le_rfl
      have ha_le_compl : a ≤ a₀ᶜ := hac.trans inf_le_right
      apply ha_ne
      apply le_antisymm _ bot_le
      calc a ≤ a₀ ⊓ a₀ᶜ := le_inf ha_le_a₀ ha_le_compl
        _ = ⊥ := inf_compl_eq_bot
    -- Every non-surjective φ : m ⟶ ⦋n⦌ sends y|_a into P.mem m a
    have hnonSurj_mem : ∀ {m : SimplexCategoryᵒᵖ} {a : B} (h : a ≤ c) (φ : m.unop ⟶ ⦋n⦌),
        ¬ Function.Surjective φ.toOrderHom →
        (L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) ∈ P.mem m a := by
      intro m a h φ hns
      obtain ⟨k, hk, e, d, hed⟩ := factor_of_not_surjective (m := m.unop.len) (n := n) φ hns
      have heq : (L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) =
          (L.map e.op).hom.app (op a)
            ((L.map d.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y)) := by
        rw [← hed, op_comp, L.map_comp]
        rfl
      rw [heq]
      exact P.isSimplicial e.op (hn_min k hk a _)
    -- Build boundary map u_y : ∂Δ[n] ⟶ E'(c)
    let u_y : (∂Δ[n] : SSet.{u}) ⟶ ((sShvToPSh B).obj E).obj (op c) :=
      { app := fun m ↦ TypeCat.ofHom fun σ ↦
          P.lift (hnonSurj_mem (a := c) le_rfl (stdSimplex.objEquiv σ.1) σ.2)
        naturality := fun m₁ m₂ θ ↦ by
          apply ConcreteCategory.hom_ext; intro σ
          change P.lift (hnonSurj_mem le_rfl (stdSimplex.objEquiv ((∂Δ[n] : SSet.{u}).map θ σ).1)
              ((∂Δ[n] : SSet.{u}).map θ σ).2) =
            (E.map θ).hom.app (op c) (P.lift (hnonSurj_mem le_rfl (stdSimplex.objEquiv σ.1) σ.2))
          rw [P.lift_map θ]
          have hgen : ∀ {x₁ x₂ : (L.obj m₂).obj.obj (op c)} (h₁ : x₁ ∈ P.mem m₂ c)
              (h₂ : x₂ ∈ P.mem m₂ c), x₁ = x₂ → P.lift h₁ = P.lift h₂ := by
            rintro _ _ _ _ rfl; rfl
          apply hgen
          have hφ : stdSimplex.objEquiv ((∂Δ[n] : SSet.{u}).map θ σ).1 =
              θ.unop ≫ stdSimplex.objEquiv σ.1 := by
            rfl
          rw [hφ, op_comp, L.map_comp]
          rfl }
    let v_y : (Δ[n] : SSet.{u}) ⟶ ((sShvToPSh B).obj D).obj (op c) :=
      SSet.yonedaEquiv.symm ((v.app (op ⦋n⦌)).hom.app (op c) y)
    have hcomm_y : CommSq u_y (SSet.boundary n).ι (((sShvToPSh B).map p).app (op c)) v_y := by
      refine ⟨?_⟩
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro σ
      change (p.app m).hom.app (op c)
          (P.lift (hnonSurj_mem (a := c) le_rfl (stdSimplex.objEquiv σ.1) σ.2)) =
        (D.map (stdSimplex.objEquiv σ.1).op).hom.app (op c) ((v.app (op ⦋n⦌)).hom.app (op c) y)
      rw [P.lift_comm_right]
      have hnatV := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (v.naturality (stdSimplex.objEquiv σ.1).op)) (op c)) y
      change (v.app m).hom.app (op c) ((L.map (stdSimplex.objEquiv σ.1).op).hom.app (op c) y) =
        (D.map (stdSimplex.objEquiv σ.1).op).hom.app (op c) ((v.app (op ⦋n⦌)).hom.app (op c) y) at hnatV
      change (v.app m).hom.app (op c)
          ((L.map (stdSimplex.objEquiv σ.1).op).hom.app (op c) ((L.obj (op ⦋n⦌)).obj.map (𝟙 (op c)) y)) = _
      rw [(L.obj (op ⦋n⦌)).obj.map_id]
      exact hnatV
    have : HasLiftingProperty (SSet.boundary n).ι (((sShvToPSh B).map p).app (op c)) :=
      hp c _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n)
    let l_y : (Δ[n] : SSet.{u}) ⟶ ((sShvToPSh B).obj E).obj (op c) := hcomm_y.lift
    let w₀ : (E.obj (op ⦋n⦌)).obj.obj (op c) := SSet.yonedaEquiv l_y
    have hw₀_p : (p.app (op ⦋n⦌)).hom.app (op c) w₀ = (v.app (op ⦋n⦌)).hom.app (op c) y := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm_y.fac_right (op ⦋n⦌))
        (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
      change (p.app (op ⦋n⦌)).hom.app (op c) w₀ =
        (D.map (𝟙 (op ⦋n⦌))).hom.app (op c) ((v.app (op ⦋n⦌)).hom.app (op c) y) at h1
      rw [D.map_id] at h1
      exact h1
    have hw₀_bdry : ∀ {m : SimplexCategoryᵒᵖ} (φ : m.unop ⟶ ⦋n⦌)
        (hns : ¬ Function.Surjective φ.toOrderHom),
        (E.map φ.op).hom.app (op c) w₀ =
          P.lift (hnonSurj_mem (a := c) le_rfl φ hns) := by
      intro m φ hns
      let s : (Δ[n] : SSet.{u}).obj m := stdSimplex.objEquiv.symm φ
      have hs_mem : s ∈ (∂Δ[n]).obj m := hns
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomm_y.fac_left m) ⟨s, hs_mem⟩
      have h2 : l_y.app m s = (E.map φ.op).hom.app (op c) w₀ := by
        have hly : l_y = SSet.yonedaEquiv.symm w₀ := (SSet.yonedaEquiv.symm_apply_apply l_y).symm
        rw [hly]
        rfl
      rw [← h2]
      exact h1
    -- Define pre-partial lift extending P by y
    let mem₁ (m : SimplexCategoryᵒᵖ) (a : B) : Set ((L.obj m).obj.obj (op a)) :=
      Set.ofPred fun z ↦ z ∈ P.mem m a ∨
        ∃ (h : a ≤ c) (φ : m.unop ⟶ ⦋n⦌),
          z = (L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y)
    have hsub₁ : ∀ {m} {a₁ a₂ : B} (h : a₁ ≤ a₂) {z},
        z ∈ mem₁ m a₂ → (L.obj m).obj.map (homOfLE h).op z ∈ mem₁ m a₁ := by
      intro m a₁ a₂ h z hz
      rcases hz with hzP | ⟨ha₂c, φ, rfl⟩
      · exact Or.inl (P.isSubpresheaf h hzP)
      · refine Or.inr ⟨h.trans ha₂c, φ, ?_⟩
        have hnat := ConcreteCategory.congr_hom ((L.map φ.op).hom.naturality (homOfLE h).op)
          ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)
        change (L.map φ.op).hom.app (op a₁)
            ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)) =
          (L.obj m).obj.map (homOfLE h).op
            ((L.map φ.op).hom.app (op a₂) ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)) at hnat
        rw [← hnat]
        have hcomp : (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op
            ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y) =
            (L.obj (op ⦋n⦌)).obj.map (homOfLE (h.trans ha₂c)).op y := by
          rw [← ConcreteCategory.comp_apply, ← (L.obj (op ⦋n⦌)).obj.map_comp]; rfl
        rw [hcomp]
    have hsimp₁ : ∀ {m₁ m₂} (θ : m₁ ⟶ m₂) {a} {z},
        z ∈ mem₁ m₁ a → (L.map θ).hom.app (op a) z ∈ mem₁ m₂ a := by
      intro m₁ m₂ θ a z hz
      rcases hz with hzP | ⟨hac, φ, rfl⟩
      · exact Or.inl (P.isSimplicial θ hzP)
      · refine Or.inr ⟨hac, θ.unop ≫ φ, ?_⟩
        rw [op_comp, L.map_comp]
        rfl
    let lift₁ : ∀ {m} {a : B} {z : (L.obj m).obj.obj (op a)},
        z ∈ mem₁ m a → (E.obj m).obj.obj (op a) := fun {m a z} hz ↦
      if hzP : z ∈ P.mem m a then P.lift hzP
      else
        let h_ex := hz.resolve_left hzP
        (E.map h_ex.choose_spec.choose.op).hom.app (op a)
          ((E.obj (op ⦋n⦌)).obj.map (homOfLE h_ex.choose).op w₀)
    have hlift₁_P : ∀ {m} {a : B} {z : (L.obj m).obj.obj (op a)}
        (hzP : z ∈ P.mem m a) (hz : z ∈ mem₁ m a), lift₁ hz = P.lift hzP := by
      intro m a z hzP hz
      dsimp only [lift₁]
      split_ifs
      rfl
    -- Key well-definedness lemma on the new cells!
    have hlift₁_cell : ∀ {m : SimplexCategoryᵒᵖ} {a : B} (h : a ≤ c) (φ : m.unop ⟶ ⦋n⦌)
        (hz : (L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) ∈ mem₁ m a),
        lift₁ hz = (E.map φ.op).hom.app (op a) ((E.obj (op ⦋n⦌)).obj.map (homOfLE h).op w₀) := by
      intro m a h φ hz
      by_cases habot : a = ⊥
      · subst habot
        exact Subsingleton.elim _ _
      · by_cases hsurj : Function.Surjective φ.toOrderHom
        · -- Surjective φ: z ∉ P.mem m a and φ is uniquely determined!
          have hz_not_P : (L.map φ.op).hom.app (op a)
              ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) ∉ P.mem m a := by
            intro hzP
            obtain ⟨s, hs⟩ := exists_section_of_surjective (m := m.unop.len) (n := n) φ hsurj
            have hmem_y : (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y ∈ P.mem (op ⦋n⦌) a := by
              have h1 := P.isSimplicial s.op hzP
              have h2 : (L.map s.op).hom.app (op a)
                  ((L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y)) =
                  (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y := by
                change ((L.map φ.op ≫ L.map s.op).hom.app (op a)) _ = _
                rw [← L.map_comp, ← op_comp, hs, op_id, L.map_id]
                rfl
              rwa [h2] at h1
            exact hy_not_mem h habot hmem_y
          have hlift_neg : lift₁ hz =
              (E.map (hz.resolve_left hz_not_P).choose_spec.choose.op).hom.app (op a)
                ((E.obj (op ⦋n⦌)).obj.map (homOfLE (hz.resolve_left hz_not_P).choose).op w₀) := by
            dsimp only [lift₁]
            split_ifs with hP
            · exact (hz_not_P hP).elim
            · rfl
          rw [hlift_neg]
          set h_ex := hz.resolve_left hz_not_P
          set h' := h_ex.choose
          set φ' := h_ex.choose_spec.choose
          have hφ_eq_val : (L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) =
              (L.map φ'.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h').op y) :=
            h_ex.choose_spec.choose_spec
          have hφ'_surj : Function.Surjective φ'.toOrderHom := by
            by_contra hnot_s
            apply hz_not_P
            rw [hφ_eq_val]
            exact hnonSurj_mem h' φ' hnot_s
          have hφ_eq : φ' = φ := by
            by_contra hne
            obtain ⟨s, hs⟩ := exists_section_not_surjective_of_ne (m := m.unop.len) (n := n)
              φ' φ hφ'_surj hne
            rcases hs with ⟨hs₁, hns₂⟩ | ⟨hs₂, hns₁⟩
            · have h1 := congrArg ((L.map s.op).hom.app (op a)) hφ_eq_val
              have hRHS : (L.map s.op).hom.app (op a)
                  ((L.map φ'.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h').op y)) =
                  (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y := by
                change ((L.map φ'.op ≫ L.map s.op).hom.app (op a)) _ = _
                rw [← L.map_comp, ← op_comp, hs₁, op_id, L.map_id]
                rfl
              have hLHS : (L.map s.op).hom.app (op a)
                  ((L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y)) =
                  (L.map (s ≫ φ).op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y) := by
                rw [op_comp, L.map_comp]; rfl
              rw [hLHS, hRHS] at h1
              exact hy_not_mem h habot (h1 ▸ hnonSurj_mem h (s ≫ φ) hns₂)
            · have h1 := congrArg ((L.map s.op).hom.app (op a)) hφ_eq_val
              have hLHS : (L.map s.op).hom.app (op a)
                  ((L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y)) =
                  (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op y := by
                change ((L.map φ.op ≫ L.map s.op).hom.app (op a)) _ = _
                rw [← L.map_comp, ← op_comp, hs₂, op_id, L.map_id]
                rfl
              have hRHS : (L.map s.op).hom.app (op a)
                  ((L.map φ'.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h').op y)) =
                  (L.map (s ≫ φ').op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE h').op y) := by
                rw [op_comp, L.map_comp]; rfl
              rw [hLHS, hRHS] at h1
              exact hy_not_mem h habot (h1.symm ▸ hnonSurj_mem h' (s ≫ φ') hns₁)
          rw [hφ_eq]
        · -- Non-surjective φ: z ∈ P.mem m a and P.lift agrees with E.map φ.op (w₀|_a)
          have hzP := hnonSurj_mem h φ hsurj
          rw [hlift₁_P hzP hz]
          have hnatE := ConcreteCategory.congr_hom ((E.map φ.op).hom.naturality (homOfLE h).op) w₀
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatE
          rw [hnatE, hw₀_bdry φ hsurj, P.lift_res h]
          have hgen : ∀ {x₁ x₂ : (L.obj m).obj.obj (op a)} (h₁ : x₁ ∈ P.mem m a)
              (h₂ : x₂ ∈ P.mem m a), x₁ = x₂ → P.lift h₁ = P.lift h₂ := by
            rintro _ _ _ _ rfl; rfl
          apply hgen
          have hnatL := ConcreteCategory.congr_hom ((L.map φ.op).hom.naturality (homOfLE h).op) y
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatL
          change _ = (L.obj m).obj.map (homOfLE h).op
            ((L.map φ.op).hom.app (op c) ((L.obj (op ⦋n⦌)).obj.map (𝟙 (op c)) y))
          rw [(L.obj (op ⦋n⦌)).obj.map_id]
          exact hnatL
    obtain ⟨P', hP'_mem, hP'_lift⟩ := exists_sheafClosePartial (i := i) (p := p) (u := u) (v := v)
      mem₁ hsub₁ hsimp₁ (fun y' ↦ Or.inl (P.contains_im y')) lift₁
      (fun {m a₁ a₂} h {z} hz ↦ by
        rcases hz with hzP | ⟨ha₂c, φ, rfl⟩
        · rw [hlift₁_P hzP (Or.inl hzP), hlift₁_P (P.isSubpresheaf h hzP) (hsub₁ h (Or.inl hzP)),
            P.lift_res h hzP]
        · rw [hlift₁_cell ha₂c φ (Or.inr ⟨ha₂c, φ, rfl⟩)]
          have hnatE := ConcreteCategory.congr_hom ((E.map φ.op).hom.naturality (homOfLE h).op)
            ((E.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op w₀)
          have hnatL := ConcreteCategory.congr_hom ((L.map φ.op).hom.naturality (homOfLE h).op)
            ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)
          change (E.map φ.op).hom.app (op a₁)
              ((E.obj (op ⦋n⦌)).obj.map (homOfLE h).op ((E.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op w₀)) =
            (E.obj m).obj.map (homOfLE h).op
              ((E.map φ.op).hom.app (op a₂) ((E.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op w₀)) at hnatE
          change (L.map φ.op).hom.app (op a₁)
              ((L.obj (op ⦋n⦌)).obj.map (homOfLE h).op ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)) =
            (L.obj m).obj.map (homOfLE h).op
              ((L.map φ.op).hom.app (op a₂) ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)) at hnatL
          rw [← hnatE]
          have hEcomp : (E.obj (op ⦋n⦌)).obj.map (homOfLE h).op
              ((E.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op w₀) =
              (E.obj (op ⦋n⦌)).obj.map (homOfLE (h.trans ha₂c)).op w₀ := by
            rw [← ConcreteCategory.comp_apply, ← (E.obj (op ⦋n⦌)).obj.map_comp]; rfl
          rw [hEcomp]
          have hgen : ∀ {x₁ x₂ : (L.obj m).obj.obj (op a₁)} (h₁ : x₁ ∈ mem₁ m a₁)
              (h₂ : x₂ ∈ mem₁ m a₁), x₁ = x₂ → lift₁ h₁ = lift₁ h₂ := by
            rintro _ _ _ _ rfl; rfl
          have heqL : (L.obj m).obj.map (homOfLE h).op
              ((L.map φ.op).hom.app (op a₂) ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y)) =
              (L.map φ.op).hom.app (op a₁)
                ((L.obj (op ⦋n⦌)).obj.map (homOfLE (h.trans ha₂c)).op y) := by
            rw [← hnatL]
            have hLcomp : (L.obj (op ⦋n⦌)).obj.map (homOfLE h).op
                ((L.obj (op ⦋n⦌)).obj.map (homOfLE ha₂c).op y) =
                (L.obj (op ⦋n⦌)).obj.map (homOfLE (h.trans ha₂c)).op y := by
              rw [← ConcreteCategory.comp_apply, ← (L.obj (op ⦋n⦌)).obj.map_comp]; rfl
            rw [hLcomp]
          rw [hgen (hsub₁ h (Or.inr ⟨ha₂c, φ, rfl⟩)) (Or.inr ⟨h.trans ha₂c, φ, rfl⟩) heqL,
            hlift₁_cell (h.trans ha₂c) φ (Or.inr ⟨h.trans ha₂c, φ, rfl⟩)])
      (fun {m₁ m₂} θ {a z} hz ↦ by
        rcases hz with hzP | ⟨hac, φ, rfl⟩
        · rw [hlift₁_P hzP (Or.inl hzP), hlift₁_P (P.isSimplicial θ hzP) (hsimp₁ θ (Or.inl hzP)),
            P.lift_map θ hzP]
        · rw [hlift₁_cell hac φ (Or.inr ⟨hac, φ, rfl⟩)]
          have hgen : ∀ {x₁ x₂ : (L.obj m₂).obj.obj (op a)} (h₁ : x₁ ∈ mem₁ m₂ a)
              (h₂ : x₂ ∈ mem₁ m₂ a), x₁ = x₂ → lift₁ h₁ = lift₁ h₂ := by
            rintro _ _ _ _ rfl; rfl
          have heqL : (L.map θ).hom.app (op a)
              ((L.map φ.op).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y)) =
              (L.map (θ.unop ≫ φ).op).hom.app (op a)
                ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y) := by
            rw [op_comp, L.map_comp]; rfl
          rw [hgen (hsimp₁ θ (Or.inr ⟨hac, φ, rfl⟩)) (Or.inr ⟨hac, θ.unop ≫ φ, rfl⟩) heqL,
            hlift₁_cell hac (θ.unop ≫ φ) (Or.inr ⟨hac, θ.unop ≫ φ, rfl⟩)]
          rw [op_comp, E.map_comp]; rfl)
      (fun {m a} y' ↦ by rw [hlift₁_P (P.contains_im y') (Or.inl (P.contains_im y')), P.lift_comm_left])
      (fun {m a z} hz ↦ by
        rcases hz with hzP | ⟨hac, φ, rfl⟩
        · rw [hlift₁_P hzP (Or.inl hzP), P.lift_comm_right]
        · rw [hlift₁_cell hac φ (Or.inr ⟨hac, φ, rfl⟩)]
          have hnatP₁ := ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (p.naturality φ.op)) (op a))
            ((E.obj (op ⦋n⦌)).obj.map (homOfLE hac).op w₀)
          have hnatP₂ := ConcreteCategory.congr_hom
            ((p.app (op ⦋n⦌)).hom.naturality (homOfLE hac).op) w₀
          have hnatV₁ := ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (fun φ ↦ φ.hom) (v.naturality φ.op)) (op a))
            ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y)
          have hnatV₂ := ConcreteCategory.congr_hom
            ((v.app (op ⦋n⦌)).hom.naturality (homOfLE hac).op) y
          change (p.app m).hom.app (op a) ((E.map φ.op).hom.app (op a)
              ((E.obj (op ⦋n⦌)).obj.map (homOfLE hac).op w₀)) =
            (D.map φ.op).hom.app (op a) ((p.app (op ⦋n⦌)).hom.app (op a)
              ((E.obj (op ⦋n⦌)).obj.map (homOfLE hac).op w₀)) at hnatP₁
          change (p.app (op ⦋n⦌)).hom.app (op a) ((E.obj (op ⦋n⦌)).obj.map (homOfLE hac).op w₀) =
            (D.obj (op ⦋n⦌)).obj.map (homOfLE hac).op ((p.app (op ⦋n⦌)).hom.app (op c) w₀) at hnatP₂
          change (v.app m).hom.app (op a) ((L.map φ.op).hom.app (op a)
              ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y)) =
            (D.map φ.op).hom.app (op a) ((v.app (op ⦋n⦌)).hom.app (op a)
              ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y)) at hnatV₁
          change (v.app (op ⦋n⦌)).hom.app (op a) ((L.obj (op ⦋n⦌)).obj.map (homOfLE hac).op y) =
            (D.obj (op ⦋n⦌)).obj.map (homOfLE hac).op ((v.app (op ⦋n⦌)).hom.app (op c) y) at hnatV₂
          rw [hnatP₁, hnatP₂, hw₀_p, ← hnatV₂, ← hnatV₁])
    have hPleP' : P ≤ P' :=
      ⟨fun m a z hzP ↦ hP'_mem m a z (Or.inl hzP),
       fun m a z hzP hzP' ↦ (hP'_lift m a z (Or.inl hzP) hzP').trans (hlift₁_P hzP (Or.inl hzP))⟩
    have hP'leP : P' ≤ P := hPmax hPleP'
    have hy_in_mem₁ : y ∈ mem₁ (op ⦋n⦌) c := by
      refine Or.inr ⟨le_rfl, 𝟙 ⦋n⦌, ?_⟩
      change y = (L.map (𝟙 (op ⦋n⦌))).hom.app (op c) ((L.obj (op ⦋n⦌)).obj.map (𝟙 (op c)) y)
      rw [L.map_id, (L.obj (op ⦋n⦌)).obj.map_id]; rfl
    have hy_in_P : y ∈ P.mem (op ⦋n⦌) c := hP'leP.1 (op ⦋n⦌) c y (hP'_mem (op ⦋n⦌) c y hy_in_mem₁)
    have hy_id : (L.obj (op ⦋n⦌)).obj.map (homOfLE (le_refl c)).op y ∈ P.mem (op ⦋n⦌) c := by
      change (L.obj (op ⦋n⦌)).obj.map (𝟙 (op c)) y ∈ P.mem (op ⦋n⦌) c
      rw [(L.obj (op ⦋n⦌)).obj.map_id]
      exact hy_in_P
    exact hy_not_mem (le_refl c) hc_ne hy_id
  -- Assemble global lift ℓ : L ⟶ E from P
  have hall' (m : SimplexCategoryᵒᵖ) (b : B) (x : (L.obj m).obj.obj (op b)) : x ∈ P.mem m b := by
    obtain ⟨m⟩ := m
    exact hall m.len b x
  let ell : L ⟶ E :=
    { app := fun m ↦ ⟨{
        app := fun b ↦ TypeCat.ofHom fun x ↦ P.lift (hall' m b.unop x)
        naturality := fun b₁ b₂ h ↦ by
          apply ConcreteCategory.hom_ext; intro x
          exact (P.lift_res (leOfHom h.unop) (hall' m b₁.unop x)).symm }⟩
      naturality := fun m₁ m₂ θ ↦ by
        apply Sheaf.hom_ext; apply NatTrans.ext; funext b; apply ConcreteCategory.hom_ext; intro x
        exact (P.lift_map θ (hall' m₁ b.unop x)).symm }
  refine ⟨⟨ell, ?_, ?_⟩⟩
  · ext m b y
    exact P.lift_comm_left y
  · ext m b x
    exact P.lift_comm_right (hall' m b.unop x)

end InjectiveLocalCollapse

end

end HigherToposTheory.LocalModelStructure
