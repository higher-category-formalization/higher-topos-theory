module

public import HigherToposTheory.Chapter6.LocalModelStructure.Assembly
public import HigherToposTheory.Chapter6.LocalModelStructure.BooleanEquivalence

import HigherToposTheory.Chapter1.KanModelStructure
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Cobase change of local equivalences along monomorphisms

Proves the cobase-change condition `LocalEquivalencesPushoutStable J` of HTT Proposition A.2.6.15
for the local equivalences of
[HTT Proposition 6.5.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=683) on an
arbitrary small site `(C, J)`.

The route:
1. Reduce to the poset site `(PathPoset C, pathTopology J)`.
2. Replace the target by a pointwise Kan complex and factor the local equivalence as a pointwise
   anodyne map followed by a pointwise Kan fibration `p`; pushouts of pointwise anodyne maps are
   pointwise anodyne.
3. `p` has local strict boundary lifts, so its Boolean localization is a pointwise trivial Kan
   fibration of simplicial sheaves on a complete Boolean algebra.
4. Pointwise left properness of the Kan–Quillen model structure and the local equivalence of the
   degreewise sheafification unit identify the Boolean localization of the cobase change as a
   local equivalence; Boolean localization reflects local equivalences.
-/

public section

open CategoryTheory CategoryTheory.Functor Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

/-! ### Section 1: Pointwise facts on simplicial presheaves -/

section Pointwise

variable {C : Type u} [SmallCategory C]

/-- A pointwise anodyne map of simplicial presheaves is a local equivalence. -/
theorem isLocalEquivalence_of_anodyne (J : GrothendieckTopology C) {X Y : Cᵒᵖ ⥤ SSet.{u}}
    (f : X ⟶ Y) (hf : ∀ c, anodyneExtensions (f.app c)) : IsLocalEquivalence J f :=
  diagramWeakEquivalences_le_localEquivalences J f fun c ↦
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1 (hf c)).2

/-- Cobase changes of pointwise anodyne maps are pointwise anodyne. -/
theorem anodyne_of_isPushout {X Y X' Y' : Cᵒᵖ ⥤ SSet.{u}} {i : X ⟶ Y} {g : X ⟶ X'}
    {g' : Y ⟶ Y'} {i' : X' ⟶ Y'} (sq : IsPushout i g g' i')
    (hg : ∀ c, anodyneExtensions (g.app c)) (c : Cᵒᵖ) : anodyneExtensions (g'.app c) :=
  anodyneExtensions.of_isPushout (sq.map ((evaluation Cᵒᵖ SSet.{u}).obj c)) (hg c)

/-- Pointwise left properness: the cobase change of a pointwise weak equivalence along a pointwise
monomorphism is a pointwise weak equivalence. -/
theorem simplicialGeometricWeakEquivalences_of_isPushout {X Y X' Y' : Cᵒᵖ ⥤ SSet.{u}}
    {i : X ⟶ Y} {g : X ⟶ X'} {g' : Y ⟶ Y'} {i' : X' ⟶ Y'} (sq : IsPushout i g g' i')
    (hi : ∀ c, Mono (i.app c)) (hg : ∀ c, simplicialGeometricWeakEquivalences (g.app c))
    (c : Cᵒᵖ) : simplicialGeometricWeakEquivalences (g'.app c) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have hLP : IsLeftProper SSet.{u} := KanModelStructure.leftProper
  have hcof : cofibrations SSet.{u} (i.app c) :=
    (HomotopicalAlgebra.cofibration_iff _).1 ((SSet.modelCategoryQuillen.cofibration_iff _).2 (hi c))
  have := hLP.isStableUnderCobaseChangeAlong _ hcof
  exact this.of_isPushout (sq.map ((evaluation Cᵒᵖ SSet.{u}).obj c)) (hg c)

/-- The `ω`-step Kan replacement `arrowHornColim (Arrow.mk (terminal.from X))` is pointwise a Kan
complex. -/
theorem kanComplex_arrowHornColim_terminal (X : Cᵒᵖ ⥤ SSet.{u}) (c : Cᵒᵖ) :
    ((arrowHornColim (Arrow.mk (terminal.from X))).obj c).KanComplex := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have hTopKan : (⊤_ SSet.{u}).KanComplex := by
    have h1 : terminal.from (⊤_ SSet.{u}) = 𝟙 (⊤_ SSet.{u}) := terminal.hom_ext _ _
    refine ⟨?_⟩
    rw [h1]
    exact MorphismProperty.id_mem _ _
  let : Fibration ((arrowHornInfProj (Arrow.mk (terminal.from X))).app c) :=
    fibration_arrowHornInfProj _ c
  let hlim := isLimitOfPreserves ((evaluation Cᵒᵖ SSet.{u}).obj c) terminalIsTerminal
  have hterm : IsTerminal ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c) :=
    IsTerminal.ofUniqueHom
      (fun Y ↦ hlim.lift { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } })
      (fun Y m ↦ hlim.uniq { pt := Y, π := { app := fun j ↦ j.as.elim, naturality := fun j ↦ j.as.elim } }
        m (fun j ↦ j.as.elim))
  let eT : ((⊤_ (Cᵒᵖ ⥤ SSet.{u})).obj c) ≅ ⊤_ SSet.{u} :=
    hterm.uniqueUpToIso terminalIsTerminal
  have hcomp : (arrowHornInfProj (Arrow.mk (terminal.from X))).app c ≫ eT.hom =
      terminal.from _ := Subsingleton.elim _ _
  let : Fibration eT.hom := inferInstance
  have : Fibration (terminal.from ((arrowHornColim (Arrow.mk (terminal.from X))).obj c)) := by
    rw [← hcomp]; exact inferInstance
  exact isFibrant_of_fibration (terminal.from _)

end Pointwise

/-! ### Section 2: The Boolean core on a poset site -/

section BooleanCore

variable {P : Type u} [PartialOrder P] (K : GrothendieckTopology P)

/-- Boolean localization preserves local strict boundary lifts. -/
theorem hasLocalSimplicialLifts_boolLocSimplicial {E D : Pᵒᵖ ⥤ SSet.{u}} (p : E ⟶ D)
    (hp_loc : HasLocalSimplicialLifts K p) :
    HasLocalSimplicialLifts (boolTopology K)
      ((sShvToPSh (BoolTarget K)).map ((boolLocSimplicial K).map p)) := by
  let B := BoolTarget K
  let JB := boolTopology K
  let Φ := boolLoc K
  let Φs := boolLocSimplicial K
  intro b n u v hsq
  have hsurj : Presheaf.IsLocallySurjective K (liftToSq (SSet.boundary n).ι p) :=
    (isLocallySurjective_liftToSq_iff K (SSet.boundary n).ι p).2
      (fun c u' v' h' ↦ hp_loc c n u' v' h')
  have hEpiΦ : Epi (Φ.map (liftToSq (SSet.boundary n).ι p)) :=
    (isLocallySurjective_iff_epi_boolLoc K _).1 hsurj
  obtain ⟨eSq, heSq⟩ := exists_iso_sqPresheafComparison Φ (SSet.boundary n).ι p
  have hEpiEval : Epi (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) := by
    have : Epi (homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
        evalLiftToSq (SSet.boundary n).ι (Φs.map p)) := by
      change Epi (homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
        evalLiftToSq (SSet.boundary n).ι ((simplicialLift Φ).map p))
      rw [← heSq]; infer_instance
    exact epi_of_epi_fac (show homPresheafComparison Φ (Δ[n] : SSet.{u}) E ≫
      evalLiftToSq (SSet.boundary n).ι (Φs.map p) = _ from rfl)
  obtain ⟨l, hl⟩ := surjective_app_of_epi (evalLiftToSq (SSet.boundary n).ι (Φs.map p)) b
    ⟨⟨u, v⟩, hsq⟩
  let l' : (Δ[n] : SSet.{u}) ⟶ ((sShvToPSh B).obj (Φs.obj E)).obj (op b) := l
  have hl₁ : (SSet.boundary n).ι ≫ l' = u := congrArg (fun t ↦ t.1.1) hl
  have hl₂ : l' ≫ ((sShvToPSh B).map (Φs.map p)).app (op b) = v := congrArg (fun t ↦ t.1.2) hl
  refine JB.superset_covering ?_ (JB.top_mem b)
  intro w g _
  refine ⟨l' ≫ ((sShvToPSh B).obj (Φs.obj E)).map g.op, ?_, ?_⟩
  · rw [← Category.assoc, hl₁]
  · rw [Category.assoc, ((sShvToPSh B).map (Φs.map p)).naturality g.op, ← Category.assoc, hl₂]

/-- If `p` has local strict boundary lifts, then its Boolean localization is a pointwise weak
equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_boolLocSimplicial {E D : Pᵒᵖ ⥤ SSet.{u}}
    (p : E ⟶ D) (hp_loc : HasLocalSimplicialLifts K p) (b : (BoolTarget K)ᵒᵖ) :
    simplicialGeometricWeakEquivalences
      (((sShvToPSh (BoolTarget K)).map ((boolLocSimplicial K).map p)).app b) := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  have h := (isPointwiseTrivialFibration_iff_hasLocalSimplicialLifts
    ((boolLocSimplicial K).map p)).2 (hasLocalSimplicialLifts_boolLocSimplicial K p hp_loc) b.unop
  have hI : SSet.modelCategoryQuillen.I.rlp = trivialFibrations SSet.{u} := by
    rw [← SSet.rlp_monomorphisms, ← SSet.modelCategoryQuillen.cofibrations_eq, cofibrations_rlp]
  rw [hI] at h
  exact h.2

/-- **Boolean core.** On a small poset site, the cobase change along a monomorphism of a map
with local strict boundary lifts is a local equivalence. -/
theorem isLocalEquivalence_of_isPushout_of_hasLocalSimplicialLifts
    {E D W Q : Pᵒᵖ ⥤ SSet.{u}} {m : E ⟶ W} {p : E ⟶ D} {p' : W ⟶ Q} {m' : D ⟶ Q}
    (sq : IsPushout m p p' m') [Mono m] (hp_loc : HasLocalSimplicialLifts K p) :
    IsLocalEquivalence K p' := by
  let B := BoolTarget K
  let JB := boolTopology K
  let Φs := boolLocSimplicial K
  let R := sShvToPSh B
  let L := sSheafify B
  let adj := sSheafifyAdjunction B
  rw [isLocalEquivalence_iff_boolLocSimplicial K p']
  let a := R.map (Φs.map m)
  let b' := R.map (Φs.map p)
  have ha : ∀ c, Mono (a.app c) := fun c ↦ inferInstance
  have hb : ∀ c, simplicialGeometricWeakEquivalences (b'.app c) :=
    simplicialGeometricWeakEquivalences_boolLocSimplicial K p hp_loc
  have sqp := IsPushout.of_hasPushout a b'
  have hinl : IsLocalEquivalence JB (pushout.inl a b') :=
    diagramWeakEquivalences_le_localEquivalences JB _
      (simplicialGeometricWeakEquivalences_of_isPushout sqp ha hb)
  have hw : a ≫ R.map (Φs.map p') = b' ≫ R.map (Φs.map m') := by
    simp only [a, b', ← Functor.map_comp, sq.w]
  let c := pushout.desc (R.map (Φs.map p')) (R.map (Φs.map m')) hw
  have hc_inl : pushout.inl a b' ≫ c = R.map (Φs.map p') := pushout.inl_desc _ _ _
  have hc_inr : pushout.inr a b' ≫ c = R.map (Φs.map m') := pushout.inr_desc _ _ _
  let ĉ : L.obj (pushout a b') ⟶ Φs.obj Q := (adj.homEquiv _ _).symm c
  have hĉ : ĉ = L.map c ≫ adj.counit.app (Φs.obj Q) := Adjunction.homEquiv_counit adj _ _ c
  -- the sheafified presheaf pushout is a pushout of the original span in `sShv B`
  let ε (X : sShv B) : L.obj (R.obj X) ≅ X := asIso (adj.counit.app X)
  have hεnat {X Y : sShv B} (φ : X ⟶ Y) :
      L.map (R.map φ) ≫ adj.counit.app Y = adj.counit.app X ≫ φ :=
    adj.counit.naturality φ
  have sq₂ : IsPushout (Φs.map m) (Φs.map p) ((ε (Φs.obj W)).inv ≫ L.map (pushout.inl a b'))
      ((ε (Φs.obj D)).inv ≫ L.map (pushout.inr a b')) :=
    (sqp.map L).of_iso (ε _) (ε _) (ε _) (Iso.refl _) (hεnat _) (hεnat _)
      (by simp) (by simp)
  have sq₃ := sq.map Φs
  have hĉ_eq : ĉ = (sq₂.isoIsPushout _ _ sq₃).hom := by
    apply sq₂.hom_ext
    · rw [IsPushout.inl_isoIsPushout_hom, hĉ, Category.assoc, ← Category.assoc (L.map _),
        ← L.map_comp, hc_inl, hεnat]
      simp [ε]
    · rw [IsPushout.inr_isoIsPushout_hom, hĉ, Category.assoc, ← Category.assoc (L.map _),
        ← L.map_comp, hc_inr, hεnat]
      simp [ε]
  have hĉ_iso : IsIso ĉ := by rw [hĉ_eq]; infer_instance
  have hc : IsLocalEquivalence JB c := by
    have hcu : c = sToSheafify B (pushout a b') ≫ R.map ĉ := by
      have h := Adjunction.homEquiv_unit adj (pushout a b') (Φs.obj Q) ĉ
      rw [show adj.homEquiv _ _ ĉ = c from Equiv.apply_symm_apply _ _] at h
      exact h
    rw [hcu]
    exact (localEquivalences JB).comp_mem _ _ (isLocalEquivalence_sToSheafify _)
      (isomorphisms_le_localEquivalences JB _ (show IsIso (R.map ĉ) from inferInstance))
  change IsLocalEquivalence JB (R.map (Φs.map p'))
  rw [← hc_inl]
  exact (localEquivalences JB).comp_mem _ _ hinl hc

/-- **Cobase-change condition on a poset site.** -/
theorem localEquivalencesPushoutStable_of_poset : LocalEquivalencesPushoutStable K := by
  let : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
  intro X Y X' Y' i g g' i' sq hi hg
  -- Step 1: Kan replacement `k : X' ⟶ KX'` of the target.
  let fX' : Arrow (Pᵒᵖ ⥤ SSet.{u}) := Arrow.mk (terminal.from X')
  let KX' := arrowHornColim fX'
  let k : X' ⟶ KX' := arrowHornInfIncl fX'
  have hk : ∀ c, anodyneExtensions (k.app c) := anodyne_arrowHornInfIncl fX'
  have hKX' : ∀ c, (KX'.obj c).KanComplex := kanComplex_arrowHornColim_terminal X'
  -- Step 2: factor `g ≫ k = j ≫ p` with `j` pointwise anodyne and `p` a pointwise Kan fibration.
  let g₁ : X ⟶ KX' := g ≫ k
  let E := arrowHornColim (Arrow.mk g₁)
  let j : X ⟶ E := arrowHornInfIncl (Arrow.mk g₁)
  let p : E ⟶ KX' := arrowHornInfProj (Arrow.mk g₁)
  have hfac : j ≫ p = g₁ := arrowHornInf_fac (Arrow.mk g₁)
  have hj : ∀ c, anodyneExtensions (j.app c) := anodyne_arrowHornInfIncl (Arrow.mk g₁)
  have hp_fib (c : Pᵒᵖ) : Fibration (p.app c) := fibration_arrowHornInfProj _ c
  have hE (c : Pᵒᵖ) : (E.obj c).KanComplex := by
    let : (KX'.obj c).KanComplex := hKX' c
    let : Fibration (p.app c) := hp_fib c
    exact isFibrant_of_fibration (p.app c)
  have hg₁ : IsLocalEquivalence K g₁ :=
    (localEquivalences K).comp_mem _ _ hg (isLocalEquivalence_of_anodyne K k hk)
  have hp : IsLocalEquivalence K p := by
    refine (localEquivalences K).of_precomp j p
      (show (localEquivalences K) j from isLocalEquivalence_of_anodyne K j hj) ?_
    change IsLocalEquivalence K (j ≫ p)
    rw [hfac]; exact hg₁
  have hp_loc : HasLocalSimplicialLifts K p :=
    (isLocalEquivalence_iff_hasLocalSimplicialLifts K p hE hKX' hp_fib).1 hp
  -- Step 3: two pushouts along `i`, pasted.
  have sq₁ := IsPushout.of_hasPushout i j
  have : Mono (pushout.inr i j) := Adhesive.mono_of_isPushout_of_mono_left sq₁
  have sq₂ := IsPushout.of_hasPushout (pushout.inr i j) p
  have hinl₁ : IsLocalEquivalence K (pushout.inl i j) :=
    isLocalEquivalence_of_anodyne K _ (anodyne_of_isPushout sq₁ hj)
  have hinl₂ : IsLocalEquivalence K (pushout.inl (pushout.inr i j) p) :=
    isLocalEquivalence_of_isPushout_of_hasLocalSimplicialLifts K sq₂ hp_loc
  have sq₁₂ := sq₁.paste_vert sq₂
  rw [hfac] at sq₁₂
  -- Step 4: compare with the pushout of `k` along `i'`.
  have sq₃ := IsPushout.of_hasPushout i' k
  have sq₀₃ := sq.paste_vert sq₃
  have hinl₃ : (localEquivalences K) (pushout.inl i' k) :=
    isLocalEquivalence_of_anodyne K _ (anodyne_of_isPushout sq₃ hk)
  let e := sq₁₂.isoIsPushout _ _ sq₀₃
  have he : (pushout.inl i j ≫ pushout.inl (pushout.inr i j) p) ≫ e.hom =
      g' ≫ pushout.inl i' k := IsPushout.inl_isoIsPushout_hom _ _ sq₁₂ sq₀₃
  have hcomp : (localEquivalences K) (g' ≫ pushout.inl i' k) := by
    rw [← he]
    exact (localEquivalences K).comp_mem _ _
      ((localEquivalences K).comp_mem _ _ hinl₁ hinl₂)
      (isomorphisms_le_localEquivalences K _ (show IsIso e.hom from inferInstance))
  exact (localEquivalences K).of_postcomp _ _ hinl₃ hcomp

end BooleanCore

/-! ### Section 3: Arbitrary small sites -/

section General

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- **Cobase-change condition (HTT Proposition 6.5.2.1 via A.2.6.15).** For any small site
`(C, J)`, the cobase change of a local equivalence along a monomorphism of simplicial presheaves
is a local equivalence. -/
theorem localEquivalencesPushoutStable : LocalEquivalencesPushoutStable J := by
  intro X Y X' Y' i g g' i' sq hi hg
  let Φ := (Functor.whiskeringLeft (PathPoset C)ᵒᵖ Cᵒᵖ SSet.{u}).obj (pathEndpoint (C := C)).op
  have sq' := sq.map Φ
  have : Mono (Φ.map i) := inferInstance
  rw [isLocalEquivalence_iff_pathTopology] at hg ⊢
  exact localEquivalencesPushoutStable_of_poset (pathTopology J) sq' this hg

end General

end

end HigherToposTheory.LocalModelStructure
