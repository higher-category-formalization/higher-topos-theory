module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.HomotopyCategoryFunctor
import HigherToposTheory.Chapter1.ModelCategoryCobaseCodiagonal
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectFirstPresentation

/-!
# The universal property of localization in the homotopy category of enriched categories

[HTT Proposition A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911), April
2017, printed p. 893. For arbitrary enriched categories `C` and `D` and a family
`ψ : W → ([1] ⟶ C)`, composition with `C ⟶ C[W⁻¹]` is an injection from the morphisms
`C[W⁻¹] ⟶ D` of `hCat_S` to the morphisms `C ⟶ D` of `hCat_S`. Its image consists of the
classes whose induced functor `hC ⥤ hD` carries each member of the family to an
isomorphism.

As in the source, `C` is replaced by a cofibrant enriched category, and the main point is
that `C[(W ⨿ W)⁻¹] = C[W⁻¹] ⨿_C C[W⁻¹]` is a cylinder object for `C[W⁻¹]` under `C`. The
inclusion of one copy of `C[W⁻¹]` inverts morphisms that are already equivalences, so it is
a weak equivalence by `weakEquivalence_toEnrichedLocalization_iff`.

Lifting the family to a cofibrant replacement uses that `[1]` is cofibrant. This follows
from the cofibrancy of the unit for the cofibrations of HTT Proposition A.3.2.4, see
`isCofibrant_walkingArrow_unit`.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory (EnrichedCat.{w,u,w} V)]

/-- For the cofibrations of HTT Proposition A.3.2.4, the enriched walking arrow `[1]` is
cofibrant as soon as the unit of the base is. -/
theorem isCofibrant_walkingArrow_unit {I : Type w} {A B : I → V} (i : ∀ k, A k ⟶ B k)
    (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
    (hC : cofibrations (EnrichedCat.{w,u,w} V) =
      weakSaturation.{w} (ofHoms (enrichedGenerator.{w,w,u} A B i)))
    [IsCofibrant (𝟙_ V)] : IsCofibrant (walkingArrow.{w} (𝟙_ V)) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro C D p hp
  rw [← cofibrations_rlp, hC, rlp_weakSaturation] at hp
  obtain ⟨hs, hm⟩ := (ObjectFirst.mixedGenerators_rlp i p).1 hp
  rw [← rlp_weakSaturation.{w}, hI, cofibrations_rlp] at hm
  refine ⟨fun {a b} _ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs (b.obj WalkingArrow.Obj.source)
  obtain ⟨y, hy⟩ := hs (b.obj WalkingArrow.Obj.target)
  have : Fibration (p.map x y) := (fibration_iff _).2 (hm x y).1
  have : WeakEquivalence (p.map x y) := (weakEquivalence_iff _).2 (hm x y).2
  let m : 𝟙_ V ⟶ (p.obj x ⟶[V] p.obj y) :=
    b.map WalkingArrow.Obj.source WalkingArrow.Obj.target ≫ eqToHom (by rw [hx, hy])
  let sq : CommSq (initial.to (C := V) (x ⟶[V] y)) (initial.to (𝟙_ V)) (p.map x y) m :=
    ⟨initialIsInitial.hom_ext _ _⟩
  refine .mk' ⟨WalkingArrow.desc (𝟙_ V) x y sq.lift, initialIsInitial.hom_ext _ _, ?_⟩
  refine WalkingArrow.ext (𝟙_ V) hx hy ?_
  refine (congrArg (· ≫ eqToHom _) sq.fac_right).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))

variable [(weakEquivalences V).IsMonoidal]

omit [ModelCategory (EnrichedCat.{w,u,w} V)] in
/-- A composite `[1] ⟶ C ⟶ D` classifies an equivalence of `D` exactly when `hC ⥤ hD`
carries the class of the given morphism of `C` to an isomorphism. -/
theorem isIso_localizedClassifiedEdge_comp_iff {C D : EnrichedCat.{w,u,w} V}
    (f : walkingArrow (𝟙_ V) ⟶ C) (g : C ⟶ D) :
    IsIso (localizedClassifiedEdge (f ≫ g)) ↔
      IsIso ((forgetHo g).map (localizedClassifiedEdge f)) := by
  rw [localizedClassifiedEdge_comp]
  exact Iff.rfl

variable [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
  {E C : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [Cofibration i] [WeakEquivalence e]
  {W : Type w} (ψ : W → (walkingArrow (𝟙_ V) ⟶ C))

include hW hProper hInvert he

/-- The object `C[W⁻¹] ⨿_C C[W⁻¹]`, which is `C[(W ⨿ W)⁻¹]` by
`isPushout_enrichedLocalization_sum`, is a cylinder object for `C[W⁻¹]` under `C`: the
inclusion of either copy of `C[W⁻¹]` is a weak equivalence. -/
theorem weakEquivalence_enrichedLocalizationReindex_inl :
    WeakEquivalence (enrichedLocalizationReindex (i := i) (ψ := ψ) (Sum.elim ψ ψ) Sum.inl
      (Sum.elim_inl ψ ψ)) := by
  let j := toEnrichedLocalization i ψ
  have : WeakEquivalence (toEnrichedLocalization i fun w ↦ ψ w ≫ j) :=
    (weakEquivalence_toEnrichedLocalization_iff i _ hW hProper hInvert e he).2
      (isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he)
  let s := isPushout_enrichedLocalization_sum i ψ ψ
  let t := (isPushout_enrichedLocalizationMap i ψ j).flip
  have h : (toEnrichedLocalization i fun w ↦ ψ w ≫ j) ≫ (t.isoIsPushout _ _ s).hom =
      enrichedLocalizationReindex (Sum.elim ψ ψ) Sum.inl (Sum.elim_inl ψ ψ) :=
    t.inl_isoIsPushout_hom _ _ s
  rw [← h]
  infer_instance

variable [IsCofibrant (walkingArrow.{w} (𝟙_ V))]

/-- `C ⟶ C[W⁻¹]` is an epimorphism in `hCat_S`. -/
theorem epi_toHoEnrichedCat_map_toEnrichedLocalization :
    Epi ((toHoEnrichedCat V).map (toEnrichedLocalization i ψ)) := by
  let R := factorizationData (cofibrations _) (trivialFibrations _) (initial.to C)
  have : Cofibration R.i := (cofibration_iff _).2 R.hi
  have : Fibration R.p := (fibration_iff _).2 R.hp.1
  have : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
  have : IsCofibrant R.Z := (isCofibrant_iff_of_isInitial R.i initialIsInitial).2 inferInstance
  let sq (w : W) : CommSq (initial.to R.Z) (initial.to _) R.p (ψ w) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  obtain ⟨ψ', rfl⟩ : ∃ ψ' : W → (walkingArrow (𝟙_ V) ⟶ R.Z), ψ = fun w ↦ ψ' w ≫ R.p :=
    ⟨fun w ↦ (sq w).lift, funext fun w ↦ ((sq w).fac_right).symm⟩
  have : WeakEquivalence (pushout.inl (toEnrichedLocalization i ψ')
      (toEnrichedLocalization i ψ')) := by
    have := weakEquivalence_enrichedLocalizationReindex_inl hW hProper hInvert i e he ψ'
    rw [← (isPushout_enrichedLocalization_sum i ψ' ψ').inl_isoPushout_hom]
    infer_instance
  have := localization_map_epi_of_weakEquivalence_pushout (toHoEnrichedCat V)
    (toEnrichedLocalization i ψ')
  have := weakEquivalence_enrichedLocalizationMap i ψ' hProper R.p
  have : IsIso ((toHoEnrichedCat V).map (enrichedLocalizationMap i ψ' R.p)) :=
    Localization.inverts _ (weakEquivalences _) _ ((weakEquivalence_iff _).1 this)
  have : Epi ((toHoEnrichedCat V).map R.p ≫
      (toHoEnrichedCat V).map (toEnrichedLocalization i fun w ↦ ψ' w ≫ R.p)) := by
    rw [← Functor.map_comp, ← toEnrichedLocalization_map, Functor.map_comp]
    infer_instance
  exact epi_of_epi ((toHoEnrichedCat V).map R.p) _

/-- HTT Proposition A.3.5.5, injectivity: two morphisms `C[W⁻¹] ⟶ D` of `hCat_S` with the
same composite with `C ⟶ C[W⁻¹]` are equal. Neither `C` nor `D` is assumed to be cofibrant
or fibrant. -/
theorem enrichedLocalization_precomp_injective (D : EnrichedCat.{w,u,w} V) :
    Function.Injective fun φ : (toHoEnrichedCat V).obj (enrichedLocalization i ψ) ⟶
      (toHoEnrichedCat V).obj D ↦ (toHoEnrichedCat V).map (toEnrichedLocalization i ψ) ≫ φ := by
  have := epi_toHoEnrichedCat_map_toEnrichedLocalization hW hProper hInvert i e he ψ
  exact fun _ _ h ↦ (cancel_epi _).1 h

/-- HTT Proposition A.3.5.5, the image: a morphism `C ⟶ D` of `hCat_S` factors through
`C ⟶ C[W⁻¹]` if and only if the functor `hC ⥤ hD` that it induces carries each member of
the family to an isomorphism. -/
theorem enrichedLocalization_precomp_range (D : EnrichedCat.{w,u,w} V) :
    Set.range (fun φ : (toHoEnrichedCat V).obj (enrichedLocalization i ψ) ⟶
      (toHoEnrichedCat V).obj D ↦ (toHoEnrichedCat V).map (toEnrichedLocalization i ψ) ≫ φ) =
    {φ | ∀ w, IsIso ((inducedHoFunctor hW φ).map (localizedClassifiedEdge (ψ w)))} := by
  let L := toHoEnrichedCat V
  have isIso_map {X Y : EnrichedCat.{w,u,w} V} (f : X ⟶ Y) [WeakEquivalence f] : IsIso (L.map f) :=
    Localization.inverts L (weakEquivalences _) f ((weakEquivalence_iff f).1 inferInstance)
  ext φ
  constructor
  · rintro ⟨χ, rfl⟩ w
    obtain ⟨a⟩ := inducedHoFunctor_comp hW (L.map (toEnrichedLocalization i ψ)) χ
    obtain ⟨b⟩ := inducedHoFunctor_map hW (toEnrichedLocalization i ψ)
    have : IsIso ((forgetHo (toEnrichedLocalization i ψ)).map (localizedClassifiedEdge (ψ w))) :=
      (isIso_localizedClassifiedEdge_comp_iff _ _).1
        (isIso_localizedClassifiedEdge_toEnrichedLocalization i ψ hW e he w)
    exact (NatIso.isIso_map_iff (a ≪≫ Functor.isoWhiskerRight b _) _).2
      ((inducedHoFunctor hW χ).map_isIso _)
  · intro hφ
    let R := factorizationData (cofibrations _) (trivialFibrations _) (initial.to C)
    have : Cofibration R.i := (cofibration_iff _).2 R.hi
    have : Fibration R.p := (fibration_iff _).2 R.hp.1
    have : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
    have : IsCofibrant R.Z :=
      (isCofibrant_iff_of_isInitial R.i initialIsInitial).2 inferInstance
    let sq (w : W) : CommSq (initial.to R.Z) (initial.to _) R.p (ψ w) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    obtain ⟨ψ', rfl⟩ : ∃ ψ' : W → (walkingArrow (𝟙_ V) ⟶ R.Z), ψ = fun w ↦ ψ' w ≫ R.p :=
      ⟨fun w ↦ (sq w).lift, funext fun w ↦ ((sq w).fac_right).symm⟩
    let S := factorizationData (trivialCofibrations _) (fibrations _) (terminal.from D)
    have : Fibration S.p := (fibration_iff _).2 S.hp
    have : WeakEquivalence S.i := (weakEquivalence_iff _).2 S.hi.2
    have : IsFibrant S.Z := (isFibrant_iff_of_isTerminal S.p terminalIsTerminal).2 inferInstance
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization L R.Z S.Z (L.map R.p ≫ φ ≫ L.map S.i)
    have hf' (w : W) : IsIso (localizedClassifiedEdge (ψ' w ≫ f)) := by
      obtain ⟨a⟩ := inducedHoFunctor_map hW f
      refine (isIso_localizedClassifiedEdge_comp_iff _ _).2 ((NatIso.isIso_map_iff a _).1 ?_)
      change IsIso ((inducedHoFunctor hW (L.map f)).map _)
      rw [hf]
      obtain ⟨b⟩ := inducedHoFunctor_comp hW (L.map R.p) (φ ≫ L.map S.i)
      obtain ⟨c⟩ := inducedHoFunctor_comp hW φ (L.map S.i)
      obtain ⟨d⟩ := inducedHoFunctor_map hW R.p
      have h : IsIso ((inducedHoFunctor hW φ).map
          ((forgetHo R.p).map (localizedClassifiedEdge (ψ' w)))) := by
        have h' := hφ w
        rw [localizedClassifiedEdge_comp] at h'
        exact h'
      exact (NatIso.isIso_map_iff
        (b ≪≫ Functor.isoWhiskerRight d _ ≪≫ Functor.isoWhiskerLeft _ c) _).2
          ((inducedHoFunctor hW (L.map S.i)).map_isIso _)
    obtain ⟨g, hg⟩ := (exists_extension_enrichedLocalization_iff i ψ' hW hProper hInvert
      e he f).2 hf'
    have := weakEquivalence_enrichedLocalizationMap i ψ' hProper R.p
    have := isIso_map (enrichedLocalizationMap i ψ' R.p)
    have := isIso_map S.i
    have := isIso_map R.p
    refine ⟨inv (L.map (enrichedLocalizationMap i ψ' R.p)) ≫ L.map g ≫
      inv (L.map S.i), ?_⟩
    change L.map _ ≫ _ = φ
    rw [← cancel_epi (L.map R.p), ← Category.assoc, ← L.map_comp, ← toEnrichedLocalization_map,
      L.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← L.map_comp_assoc, hg, hf]
    simp

end

end HigherToposTheory.EnrichedModel
