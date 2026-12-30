module

public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.KappaCompactLeftFibrations
import HigherToposTheory.Chapter5.LocallySmallFunctorQuasicategories
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.CompactSubobjectStability.CompactLimitStability

/-!
# Accessibility and presentability of spaces and presheaf ∞-categories

Formalization of:

- **HTT Example 5.4.2.7** (April 9, 2017, printed p. 425, PDF p. 443): for every small
  simplicial set `A : SSet.{u}` and every `u`-small regular cardinal `κ`, the presheaf
  quasicategory `printedPresheaves A` is `κ`-accessible (`IsKappaAccessibleQuasicategory`),
  hence accessible (`IsAccessibleQuasicategory`). Specializing to `A = Δ[0]` via
  `presheaves.pointIso` yields `κ`-accessibility and accessibility of the ∞-category of spaces
  `spaces.{u}`.
- **HTT Definition 5.5.0.1** (printed p. 456, PDF p. 474): `IsPresentableQuasicategory`
  (defined in `HigherToposTheory.Chapter6.SlicePresentability`), combining accessibility with
  small colimits.
- **HTT Example 5.5.1.8** (printed p. 461, PDF p. 479): `spaces.{u}` is presentable, and more
  generally `printedPresheaves A` is presentable for every small simplicial set `A : SSet.{u}`,
  together with one-step universe-lifted variants.

## Scope Note

`IsAccessibleQuasicategory` and `IsPresentableQuasicategory` (`SlicePresentability.lean`) use
the compact-generation accessibility characterization of HTT Proposition 5.4.2.2(3) (with local
smallness) rather than the literal `Ind_κ` equivalence of printed HTT Definition 5.4.2.1.
Full ledger credit against printed 5.4.2.7, 5.5.0.1, and 5.5.1.8 is conditional on the reverse
bridge HTT Proposition 5.4.2.2 `(3) ⇒ (1)` / Proposition 5.3.5.12 (Hub `#3041`, `#3953`,
Book `#1515`).

## Proof outline

For a small simplicial set `A : SSet.{u}` and a regular cardinal `κ : Cardinal.{u}`:

1. Every Yoneda representable `printedYonedaVertex a` is completely compact
   (`isCompletelyCompact_printedYonedaVertex`), hence `κ`-compact.
2. By HTT Corollary 5.3.4.15 (`IsKappaCompactObject.of_isColimitDiagram_smallCardinal`), every
   `κ`-small colimit of representables in `printedPresheaves A` is `κ`-compact.
3. By Eilenberg-Zilber (`SSet.exists_nonDegenerate`), every `κ`-small simplicial set has fewer
   than `κ` simplices in every degree and therefore has an isomorphic model whose simplex
   sets are subsets of `κ.out`. Thus all `κ`-small simplicial diagrams `L ⟶ A` are parametrized
   up to isomorphism by a `Type u` index type `SmallSimplicialDiagram A κ`.
4. Choosing a colimit cone for each diagram gives a `u`-small set of `κ`-compact vertices of
   `printedPresheaves A`, whose full subcategory is essentially `u`-small by local `u`-smallness
   (`locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall`).
5. For any presheaf `X : (printedPresheaves A) _⦋0⦌`, decomposing its `u`-small Yoneda density
   colimit cone (`isColimitDiagram_printedYonedaDensityCone`) over the `u`-small `κ`-filtered
   poset `SmallSubcomplex K κ` via HTT Corollary 4.2.3.10/4.2.3.11 expresses `X` as a `u`-small
   `κ`-filtered colimit of diagrams landing in the `u`-small `κ`-compact generator.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Cardinal CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Local smallness, small colimits, and complete compactness -/

/-- `printedPresheaves A` is locally `u`-small for every small simplicial set `A : SSet.{u}`. -/
theorem isLocallySmallQuasicategory_printedPresheaves (A : SSet.{u}) :
    IsLocallySmallQuasicategory.{u, u + 1} (printedPresheaves A) :=
  locallySmall_printedPresheaves A

/-- The ∞-category of spaces `spaces.{u}` is locally `u`-small. -/
theorem isLocallySmallQuasicategory_spaces :
    IsLocallySmallQuasicategory.{u, u + 1} spaces.{u} :=
  locallySmall_spaces

private theorem isColimitDiagram_comp_iso {K C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (e : C ≅ D) (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ e.hom) :=
  (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom) q).2 hq

/-- `printedPresheaves A` has all `u`-small colimits. -/
theorem admitsSmallColimits_printedPresheaves (A : SSet.{u}) :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (printedPresheaves A) := by
  intro K hK d
  let L := SSet.uliftFunctor.{u + 1, u + 1}
  let : FunctorToTypes.Small.{u} (L.obj K) := fun n ↦
    small_of_injective (f := ULift.down) ULift.down_injective
  let : (L.obj (printedPresheaves A)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨q, hqBase, hqCol⟩ :=
    admitsSmallColimits_presheaves.{u, u + 1} A (L.map d)
  let eK : L.obj K ≅ K :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)
  let eP : L.obj (printedPresheaves A) ≅ printedPresheaves A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (fun _ ↦ rfl)
  have hNat : eK.inv ≫ L.map d ≫ eP.hom = d := by
    apply SSet.hom_ext; intro n; ext x; rfl
  let q' : simplicialRightCone K ⟶ printedPresheaves A :=
    (simplicialRightConeFunctor.map eK.inv ≫ q) ≫ eP.hom
  refine ⟨q', ?_, ?_⟩
  · dsimp only [q']
    rw [← Category.assoc, ← Category.assoc, ← simplicialRightConeDiagram.naturality eK.inv,
      Category.assoc, Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app _), hqBase]
    exact hNat
  · exact isColimitDiagram_comp_iso eP _
      (((isCofinal_of_isIso eK.inv).isColimitDiagram_reindex_iff q).2 hqCol)

set_option backward.isDefEq.respectTransparency false in
/-- The ∞-category of spaces `spaces.{u}` has all `u`-small colimits. -/
theorem admitsSmallColimits_spaces :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u} := by
  intro K hK d
  obtain ⟨q, hqBase, hqCol⟩ :=
    admitsSmallColimits_printedPresheaves (Δ[0] : SSet.{u}) (d ≫ presheaves.pointIso.inv)
  refine ⟨q ≫ presheaves.pointIso.hom, ?_, ?_⟩
  · rw [← Category.assoc, hqBase, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · exact (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso presheaves.pointIso.hom) q).2 hqCol

/-- Every completely compact object in a quasicategory having `u`-small `κ`-filtered colimits
is `κ`-compact. -/
theorem IsCompletelyCompact.isKappaCompactObject {C : SSet.{u + 1}} {κ : Cardinal.{u}}
    {x : C _⦋0⦌} (hC : HasSmallKappaFilteredColimits.{u + 1, u, u} C κ)
    (hx : IsCompletelyCompact.{u, u + 1} x) :
    IsKappaCompactObject.{u + 1, u, u} κ x := by
  let : C.Quasicategory := hC.quasicategory
  refine (isKappaCompactObject_iff_isSmallKappaContinuous x).2 ?_
  refine ⟨hasSmallKappaFilteredColimits_ulift_iff.{u + 1, u, u}.2 hC, inferInstance,
    fun {K} _ _ c hc ↦ ?_⟩
  exact (isCompletelyCompact_iff_preservesSmallColimits.{u, u + 1} x).1 hx c hc

/-! ### Section 2: `Type u` parametrization of `κ`-small simplicial diagrams in `A` -/

private structure SmallSSetData (κ : Cardinal.{u}) where
  obj : SimplexCategoryᵒᵖ → Set κ.out
  map : ∀ {d e : SimplexCategoryᵒᵖ}, (d ⟶ e) → obj d → obj e
  map_id : ∀ {d : SimplexCategoryᵒᵖ} (x : obj d), map (𝟙 d) x = x
  map_comp : ∀ {d e f : SimplexCategoryᵒᵖ} (φ : d ⟶ e) (ψ : e ⟶ f) (x : obj d),
    map (φ ≫ ψ) x = map ψ (map φ x)

private def SmallSSetData.toSSet {κ : Cardinal.{u}} (D : SmallSSetData κ) : SSet.{u} where
  obj d := D.obj d
  map φ := TypeCat.ofHom (D.map φ)
  map_id d := by
    ext x
    exact congrArg Subtype.val (D.map_id x)
  map_comp φ ψ := by
    ext x
    exact congrArg Subtype.val (D.map_comp φ ψ x)

private structure SmallSimplicialDiagram (A : SSet.{u}) (κ : Cardinal.{u}) where
  shape : SmallSSetData κ
  hCard : HasCardinalLT shape.toSSet.N κ
  diag : shape.toSSet ⟶ A

private theorem hasCardinalLT_obj_of_nonDegenerate {L : SSet.{v}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hL : HasCardinalLT L.N κ) (d : SimplexCategoryᵒᵖ) :
    HasCardinalLT (L.obj d) κ := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  rcases d with ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let Code := Σ m : Fin (n + 1), (⦋n⦌ ⟶ ⦋m.val⦌) × L.nonDegenerate m.val
    have hFinIdx : HasCardinalLT (Fin (n + 1)) κ :=
      hasCardinalLT_of_finite _ _ hκ.aleph0_le
    have hFiber (m : Fin (n + 1)) : HasCardinalLT ((⦋n⦌ ⟶ ⦋m.val⦌) × L.nonDegenerate m.val) κ := by
      let : Finite (⦋n⦌ ⟶ ⦋m.val⦌) :=
        Finite.of_injective (fun f : ⦋n⦌ ⟶ ⦋m.val⦌ ↦ (f.toOrderHom : Fin (n + 1) → Fin (m.val + 1)))
          (fun f₁ f₂ h ↦ by
            ext i
            exact congrArg Fin.val (congrFun h i))
      have hHom : HasCardinalLT (⦋n⦌ ⟶ ⦋m.val⦌) κ := hasCardinalLT_of_finite _ _ hκ.aleph0_le
      have hND : HasCardinalLT (L.nonDegenerate m.val) κ :=
        hL.of_injective (fun y ↦ SSet.N.mk y.val y.property) (fun y₁ y₂ h ↦
          Subtype.ext ((SSet.S.ext_iff _ _).1 (congrArg SSet.N.toS h)))
      exact (hasCardinalLT_sigma (fun _ : ⦋n⦌ ⟶ ⦋m.val⦌ ↦ L.nonDegenerate m.val) κ hHom
        (fun _ ↦ hND)).of_injective (fun p ↦ ⟨p.1, p.2⟩) (fun p₁ p₂ h ↦ by
          cases p₁; cases p₂; cases h; rfl)
    have hCode : HasCardinalLT Code κ := hasCardinalLT_sigma _ κ hFinIdx hFiber
    have hex : ∀ x : L _⦋n⦌, ∃ c : Code, L.map c.2.1.op c.2.2.val = x := by
      intro x
      obtain ⟨m, f, hf, y, rfl⟩ := L.exists_nonDegenerate x
      exact ⟨⟨⟨m, Nat.lt_succ_of_le (SimplexCategory.len_le_of_epi f)⟩, f, y⟩, rfl⟩
    choose code hrec using hex
    refine hCode.of_injective code ?_
    intro x₁ x₂ h
    rw [← hrec x₁, ← hrec x₂, h]

private theorem exists_smallSimplicialDiagram {A : SSet.{u}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {L : SSet.{u + 1}} (hL : HasCardinalLT L.N κ)
    (g : L ⟶ SSet.uliftFunctor.{u + 1, u}.obj A) :
    ∃ (t : SmallSimplicialDiagram A κ) (e : SSet.uliftFunctor.{u + 1, u}.obj t.shape.toSSet ≅ L),
      e.hom ≫ g = SSet.uliftFunctor.{u + 1, u}.map t.diag := by
  have hEmb (d : SimplexCategoryᵒᵖ) : ∃ ι : L.obj d → κ.out, Function.Injective ι := by
    have hCard := hasCardinalLT_obj_of_nonDegenerate hκ hL d
    have hCardLift : HasCardinalLT (L.obj d) (Cardinal.lift.{u + 1} κ) :=
      (hasCardinalLT_lift_iff (L.obj d) κ).2 hCard
    have hLe : Cardinal.mk (L.obj d) ≤ Cardinal.mk (ULift.{u + 1} κ.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out]
      exact ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hCardLift).le
    obtain ⟨⟨ι, hι⟩⟩ := (Cardinal.le_def (L.obj d) (ULift.{u + 1} κ.out)).1 hLe
    exact ⟨fun x ↦ (ι x).down, ULift.down_injective.comp hι⟩
  choose ι hι using hEmb
  let eqv (d : SimplexCategoryᵒᵖ) : L.obj d ≃ Set.range (ι d) := Equiv.ofInjective (ι d) (hι d)
  let shape : SmallSSetData κ :=
    { obj := fun d ↦ Set.range (ι d)
      map := fun {d e} φ x ↦ eqv e (L.map φ ((eqv d).symm x))
      map_id := fun {d} x ↦ by
        simp [eqv]
      map_comp := fun {d e f} φ ψ x ↦ by
        simp [eqv] }
  let eIso : SSet.uliftFunctor.{u + 1, u}.obj shape.toSSet ≅ L :=
    NatIso.ofComponents (fun d ↦ (Equiv.ulift.trans (eqv d).symm).toIso) (by
      intro d e φ
      ext x
      change (eqv e).symm (eqv e (L.map φ ((eqv d).symm x.down))) = L.map φ ((eqv d).symm x.down)
      exact (eqv e).symm_apply_apply _)
  have hShapeCard : HasCardinalLT shape.toSSet.N κ := by
    have hLift : HasCardinalLT (SSet.uliftFunctor.{u + 1, u}.obj shape.toSSet).N κ :=
      hasCardinalLT_nonDegenerate_of_epi eIso.inv hL
    refine hLift.of_injective
      (fun x : shape.toSSet.N ↦ SSet.N.mk (ULift.up x.simplex) (by
        intro hdeg
        rcases hdeg with ⟨m, hm, f, y, hy⟩
        exact x.nonDegenerate ⟨m, hm, f, y.down, congrArg ULift.down hy⟩)) ?_
    intro x y h
    obtain ⟨n, x, rfl⟩ := x.mk_surjective
    obtain ⟨m, y, rfl⟩ := y.mk_surjective
    have hdim : n = m := congrArg (fun z : (SSet.uliftFunctor.{u + 1, u}.obj shape.toSSet).N ↦ z.dim) h
    subst hdim
    have hs := congrArg SSet.N.toS h
    dsimp only at hs
    have hEq := (SSet.S.ext_iff _ _).1 hs
    exact (SSet.N.ext_iff _ _).2 (congrArg SSet.S.mk (ULift.up.inj hEq))
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u, u + 1}
  let diag : shape.toSSet ⟶ A := ff.preimage (eIso.hom ≫ g)
  refine ⟨⟨shape, hShapeCard, diag⟩, eIso, ?_⟩
  exact (ff.map_preimage (eIso.hom ≫ g)).symm

private theorem small_smallSubcomplex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{u}) : Small.{u} (SmallSubcomplex K κ) := by
  let : ∀ n : ℕ, Small.{u} (Set (K _⦋n⦌)) := fun n ↦
    small_of_injective (f := fun s : Set (K _⦋n⦌) ↦ (equivShrink (K _⦋n⦌)) '' s)
      (Set.image_injective.2 (equivShrink (K _⦋n⦌)).injective)
  have hSub : Small.{u} K.Subcomplex :=
    small_of_injective (f := fun (S : K.Subcomplex) (n : ℕ) ↦ (S.obj (op ⦋n⦌) : Set (K _⦋n⦌)))
      (fun S₁ S₂ h ↦ by
        apply le_antisymm
        · rintro ⟨d⟩ x hx
          induction d using SimplexCategory.rec with
          | _ n => exact (congrFun h n).le hx
        · rintro ⟨d⟩ x hx
          induction d using SimplexCategory.rec with
          | _ n => exact (congrFun h n).ge hx)
  exact small_of_injective Subtype.val_injective

private theorem small_nerve_smallSubcomplex {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (κ : Cardinal.{u}) : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := by
  let : Small.{u} (SmallSubcomplex K κ) := small_smallSubcomplex κ
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    exact small_of_injective (f := fun (c : (nerve (SmallSubcomplex K κ)) _⦋n⦌) (i : Fin (n + 1)) ↦
      c.obj i) (fun c₁ c₂ h ↦ ComposableArrows.ext (fun i ↦ congrFun h i) (by subsingleton))

private theorem hasCardinalLT_ulift_N_same {X : SSet.{u}} {κ : Cardinal.{u}}
    (hX : HasCardinalLT X.N κ) :
    HasCardinalLT (SSet.uliftFunctor.{u + 1, u}.obj X).N κ := by
  refine hX.of_injective
    (fun x : (SSet.uliftFunctor.{u + 1, u}.obj X).N ↦ SSet.N.mk x.simplex.down (by
      intro hdeg
      rcases hdeg with ⟨m, hm, f, y, hy⟩
      exact x.nonDegenerate ⟨m, hm, f, ULift.up y, congrArg ULift.up hy⟩)) ?_
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  have hdim : n = m := congrArg (fun z : X.N ↦ z.dim) h
  subst hdim
  have hEq : x.val.down = y.val.down := (SSet.S.ext_iff _ _).1 (congrArg SSet.N.toS h)
  exact (SSet.N.ext_iff _ _).2 (congrArg SSet.S.mk (ULift.down_injective hEq))

private theorem simplicialUndercategoryProjection_app_symm {K C : SSet.{v}} (p : K ⟶ C)
    (c : { f : simplicialJoin K Δ[0] ⟶ C // simplicialJoinInl K Δ[0] ≫ f = p }) :
    (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm c) = colimitConeApex c.1 := by
  have h1 : SSet.yonedaEquiv.symm ((simplicialUndercategoryProjection p).app (op ⦋0⦌)
      ((simplicialUndercategoryVertexEquiv p).symm c)) =
      simplicialRightConePoint.app K ≫ c.1 := by
    rw [← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryVertexEquiv_symm_apply,
      simplicialUndercategoryProjection_homEquiv]
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv h1)

/-! ### Section 3: HTT Example 5.4.2.7 — accessibility of presheaves and spaces -/

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Example 5.4.2.7 (presheaves, `κ`-accessible form).** For every small simplicial set
`A : SSet.{u}` and every `u`-small regular cardinal `κ`, `printedPresheaves A` is
`κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_printedPresheaves (A : SSet.{u}) {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} (printedPresheaves A) κ := by
  let P := printedPresheaves A
  let : P.Quasicategory := inferInstance
  have hAdmits : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} P :=
    admitsSmallColimits_printedPresheaves A
  have hCol : HasSmallKappaFilteredColimits.{u + 1, u, u} P κ :=
    ⟨inferInstance, hκ, fun {K} hKs _ d ↦ hAdmits d⟩
  have hLoc : IsLocallySmallQuasicategory.{u, u + 1} P :=
    isLocallySmallQuasicategory_printedPresheaves A
  -- Choose a colimit cone in `P` for every `κ`-small diagram `L ⟶ A` composed with Yoneda.
  let Idx := SmallSimplicialDiagram A κ
  let chooseCone (t : Idx) :
      { c : simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj t.shape.toSSet) ⟶ P //
        simplicialRightConeDiagram.app _ ≫ c =
          SSet.uliftFunctor.{u + 1, u}.map t.diag ≫ printedYonedaEmbedding A ∧
          IsColimitDiagram c } := by
    let : FunctorToTypes.Small.{u} (SSet.uliftFunctor.{u + 1, u}.obj t.shape.toSSet) :=
      fun _ ↦ small_of_injective ULift.down_injective
    have hEx := hAdmits (SSet.uliftFunctor.{u + 1, u}.map t.diag ≫ printedYonedaEmbedding A)
    exact ⟨hEx.choose, hEx.choose_spec⟩
  let rep (t : Idx) : P _⦋0⦌ := colimitConeApex (chooseCone t).1
  have hRepComp (t : Idx) : IsKappaCompactObject.{u + 1, u, u} κ (rep t) := by
    refine IsKappaCompactObject.of_isColimitDiagram_smallCardinal hCol
      (hasCardinalLT_ulift_N_same t.hCard) (chooseCone t).1 (chooseCone t).2.2 fun l ↦ ?_
    rw [(chooseCone t).2.1]
    exact IsCompletelyCompact.isKappaCompactObject hCol
      (isCompletelyCompact_printedYonedaVertex (t.diag.app (op ⦋0⦌) l.down))
  -- Build the essentially `u`-small full subcategory `Bκ` spanned by the chosen apices.
  let S : Set (P _⦋0⦌) := Set.range rep
  let : Small.{u} S := small_range rep
  let P_small : ObjectProperty P.HomotopyCategory := fun v ↦ SSet.HomotopyCategory.objEquiv v ∈ S
  let P_rep : ObjectProperty P.HomotopyCategory :=
    fun v ↦ ∃ t : Idx, Nonempty (v ≅ SSet.HomotopyCategory.mk (rep t))
  let F_small := fullSubcategory P P_small
  let F_rep := fullSubcategory P P_rep
  obtain ⟨Bκ, hSmallBκ, hBκq, eSmall, heSmall⟩ :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall P).1 hLoc S inferInstance
  let : Bκ.Quasicategory := hBκq
  let : FunctorToTypes.Small.{u} Bκ := hSmallBκ
  let : InnerFibration F_small.ι := innerFibration_fullSubcategory_ι P_small
  let : InnerFibration F_rep.ι := innerFibration_fullSubcategory_ι P_rep
  let : F_small.toSSet.Quasicategory := quasicategory_of_innerFibration F_small.ι
  let : F_rep.toSSet.Quasicategory := quasicategory_of_innerFibration F_rep.ι
  have hLe : F_small ≤ F_rep := by
    intro d x hx
    rw [mem_fullSubcategory_obj] at hx ⊢
    intro v
    rcases hx v with ⟨t, ht⟩
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk ht.symm)⟩⟩
  let j : F_small.toSSet ⟶ F_rep.toSSet := Subcomplex.homOfLE hLe
  have hj_cat : categoricalEquivalences j := by
    rw [LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
    refine ⟨⟨fun v ↦ ?_⟩, fun x y ↦ ?_⟩
    · let vP := SSet.HomotopyCategory.objEquiv v
      have hvProp : P_rep (SSet.HomotopyCategory.mk vP.val) :=
        (mem_fullSubcategory_obj_zero P_rep vP.val).1 vP.property
      obtain ⟨t, ⟨eV⟩⟩ := hvProp
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι P_rep).ordinary
      let w : F_small.toSSet _⦋0⦌ :=
        ⟨rep t, (mem_fullSubcategory_obj_zero P_small (rep t)).2 ⟨t, rfl⟩⟩
      refine ⟨SSet.HomotopyCategory.mk w, ⟨?_⟩⟩
      have hEq1 : (SSet.mapHomotopyCategory F_rep.ι).obj
          ((SSet.mapHomotopyCategory j).obj (SSet.HomotopyCategory.mk w)) =
          SSet.HomotopyCategory.mk (rep t) := rfl
      have hEq2 : (SSet.mapHomotopyCategory F_rep.ι).obj v =
          SSet.HomotopyCategory.mk vP.val := by
        have hv' : v = SSet.HomotopyCategory.mk vP :=
          (SSet.HomotopyCategory.objEquiv.symm_apply_apply v).symm
        rw [hv']; rfl
      exact ff.preimageIso (eqToIso hEq1 ≪≫ eV.symm ≪≫ eqToIso hEq2.symm)
    · let mJ := LeanFormalizations.Quasicategories.rightMappingSpaceMap j x y
      let mR := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      let mS := LeanFormalizations.Quasicategories.rightMappingSpaceMap F_small.ι x y
      let : IsIso mS := isIso_rightMappingSpaceMap_fullSubcategory_ι P_small x y
      let : IsIso mR := isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep
        (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
      have hCompMap : mJ ≫ mR = mS :=
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp j F_rep.ι x y).symm
      have hJiso : IsIso mJ := by
        refine ⟨⟨mR ≫ inv mS, ?_, ?_⟩⟩
        · rw [← Category.assoc, hCompMap, IsIso.hom_inv_id]
        · apply (cancel_mono mR).1
          rw [Category.assoc, Category.assoc, hCompMap, IsIso.inv_hom_id, Category.comp_id,
            Category.id_comp]
      exact hasSimplicialHomotopyInverse_of_isIso mJ
  let eRep : Bκ ⟶ F_rep.toSSet := eSmall ≫ j
  have heRep : categoricalEquivalences eRep :=
    categoricalEquivalences.comp_mem _ _ heSmall hj_cat
  let fκ : Bκ ⟶ P := eRep ≫ F_rep.ι
  have hfκ : SimplicialMap.IsFullyFaithful fκ := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
    intro x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fκ.app (op ⦋0⦌) x) (fκ.app (op ⦋0⦌) y)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have h1 := ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      eRep).1 heRep).2 x y
    have h2 : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMap F_rep.ι
        (eRep.app (op ⦋0⦌) x) (eRep.app (op ⦋0⦌) y)) :=
      isIso_rightMappingSpaceMap_fullSubcategory_ι P_rep _ _
    have h1Iso : IsIso (toKanHomotopyCategory.{u + 1}.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap eRep x y)) :=
      (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h1
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
    infer_instance
  have hCompκ (b : Bκ _⦋0⦌) : IsKappaCompactObject.{u + 1, u, u} κ (fκ.app (op ⦋0⦌) b) := by
    have hb : P_rep (SSet.HomotopyCategory.mk (fκ.app (op ⦋0⦌) b)) :=
      (mem_fullSubcategory_obj_zero P_rep _).1 (eRep.app (op ⦋0⦌) b).property
    obtain ⟨t, ⟨et⟩⟩ := hb
    exact (hRepComp t).of_iso et.symm
  obtain ⟨gRep, _, hgRep_eRep⟩ := (categoricalEquivalences_iff_exists_inverse eRep).1 heRep
  have hgRep_hom : AreHomotopic (gRep ≫ eRep) (𝟙 F_rep.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgRep_eRep
  refine ⟨hCol, Bκ, inferInstance, inferInstance, fκ, hfκ, hCompκ, fun X ↦ ?_⟩
  -- Decompose the `u`-small Yoneda density colimit cone of `X` over `SmallSubcomplex K κ`.
  let K := printedYonedaDensityIndex A X
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall A X
  let p := printedYonedaDensityDiagram A X
  let F := DiagramDecomposition.subcomplexDiagram (smallSubcomplexFamily K κ)
  have hStageEx (I : SmallSubcomplex K κ) :
      ∃ q : simplicialRightCone (F.obj I).left ⟶ P,
        simplicialRightConeDiagram.app (F.obj I).left ≫ q = (F.obj I).hom ≫ p ∧
          IsColimitDiagram q := by
    let : FunctorToTypes.Small.{u} (F.obj I).left :=
      fun d ↦ small_of_injective Subtype.val_injective
    exact hAdmits ((F.obj I).hom ≫ p)
  choose qStage hqBase hqCol using hStageEx
  obtain ⟨r, hrPrefix, hrCone⟩ :=
    DiagramDecomposition.exists_decomposition_extension F p qStage hqBase hqCol
  have hrStageCol (I : SmallSubcomplex K κ) :
      IsColimitDiagram (DiagramDecomposition.coneMap F I ≫ r) := by
    rw [hrCone I]
    exact hqCol I
  -- Transfer the density colimit cone `printedYonedaDensityCone A X` to a colimit cone for
  -- `d := nerveInclusion F ≫ r` with apex `X`.
  let d : nerve (SmallSubcomplex K κ) ⟶ P := DiagramDecomposition.nerveInclusion F ≫ r
  have hApexDens :
      (simplicialUndercategoryProjection p).app (op ⦋0⦌)
        ((simplicialUndercategoryVertexEquiv p).symm
          ⟨printedYonedaDensityCone A X, printedYonedaDensityCone_diagram A X⟩) = X := by
    rw [simplicialUndercategoryProjection_app_symm]
    exact (congrArg SSet.yonedaEquiv (printedYonedaDensityCone_apex A X)).trans
      (SSet.yonedaEquiv_const X)
  have hInitDens :
      SimplicialMap.IsHInitial
        ((simplicialUndercategoryVertexEquiv p).symm
          ⟨printedYonedaDensityCone A X, printedYonedaDensityCone_diagram A X⟩) := by
    rw [← isInfinityColimit_iff_isHInitial, isInfinityColimit_iff_isColimitDiagram,
      Equiv.apply_symm_apply]
    exact isColimitDiagram_printedYonedaDensityCone A X
  obtain ⟨hnd, hdeg⟩ := smallSubcomplexFamily_simplexLiftConditions K hκ
  obtain ⟨cVert, hcApex, hcInit⟩ :=
    (DiagramDecomposition.exists_colimit_at_iff_of_simplexLiftConditions F p r hrPrefix
      hrStageCol hnd hdeg X).1 ⟨_, hApexDens, hInitDens⟩
  let cPair := simplicialUndercategoryVertexEquiv d cVert
  let c : simplicialRightCone (nerve (SmallSubcomplex K κ)) ⟶ P := cPair.1
  have hcBase : simplicialRightConeDiagram.app (nerve (SmallSubcomplex K κ)) ≫ c = d := cPair.2
  have hcCol : IsColimitDiagram c :=
    (isInfinityColimit_iff_isColimitDiagram d cVert).1
      ((isInfinityColimit_iff_isHInitial d cVert).2 hcInit)
  have hcApexEq : colimitConeApex c = X := by
    have h1 := simplicialUndercategoryProjection_app_symm d cPair
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm.trans hcApex
  -- Show every vertex of `d` lies in `F_rep`.
  have hdMem (k : (nerve (SmallSubcomplex K κ)) _⦋0⦌) :
      P_rep (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) k)) := by
    let I : SmallSubcomplex K κ := nerveEquiv k
    have hk : nerveEquiv.symm I = k := Equiv.symm_apply_apply nerveEquiv k
    let gI : (F.obj I).left ⟶ SSet.uliftFunctor.{u + 1, u}.obj A :=
      (F.obj I).hom ≫
        PointwiseKanExtension.linkProjection (printedYonedaEmbedding A) (SSet.const X)
    obtain ⟨t, eI, heI⟩ := exists_smallSimplicialDiagram hκ I.property gI
    let cI' : simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj t.shape.toSSet) ⟶ P :=
      simplicialRightConeFunctor.map eI.hom ≫ (DiagramDecomposition.coneMap F I ≫ r)
    have hcI'Col : IsColimitDiagram cI' :=
      ((isCofinal_of_isIso eI.hom).isColimitDiagram_reindex_iff _).2 (hrStageCol I)
    have hcI'Base :
        simplicialRightConeDiagram.app _ ≫ cI' =
          SSet.uliftFunctor.{u + 1, u}.map t.diag ≫ printedYonedaEmbedding A := by
      dsimp only [cI']
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality eI.hom, Category.assoc,
        hrCone I]
      change eI.hom ≫ (simplicialRightConeDiagram.app (F.obj I).left ≫ qStage I) = _
      rw [hqBase I, ← Category.assoc, ← Category.assoc]
      change (eI.hom ≫ gI) ≫ printedYonedaEmbedding A = _
      rw [heI]
    have hSameBase :
        AreHomotopic (simplicialRightConeDiagram.app _ ≫ cI')
          (simplicialRightConeDiagram.app _ ≫ (chooseCone t).1) := by
      rw [hcI'Base, (chooseCone t).2.1]
      exact AreHomotopic.refl _
    obtain ⟨eApex⟩ :=
      nonempty_iso_colimitConeApex_of_areHomotopic_base hcI'Col (chooseCone t).2.2 hSameBase
    have hApexEq : colimitConeApex cI' = d.app (op ⦋0⦌) k := by
      have hp : simplicialRightConePoint.app _ ≫ simplicialRightConeFunctor.map eI.hom =
          simplicialRightConePoint.app (F.obj I).left :=
        (simplicialJoinInr_naturality eI.hom (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)
      have h1 : colimitConeApex cI' = colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) :=
        congrArg SSet.yonedaEquiv (by
          change simplicialRightConePoint.app _ ≫
            simplicialRightConeFunctor.map eI.hom ≫ (DiagramDecomposition.coneMap F I ≫ r) = _
          rw [← Category.assoc, hp]; rfl)
      have h2 : colimitConeApex (DiagramDecomposition.coneMap F I ≫ r) =
          r.app (op ⦋0⦌) (DiagramDecomposition.vertex F I) := by
        change r.app (op ⦋0⦌) ((DiagramDecomposition.coneMap F I).app (op ⦋0⦌)
          (simplicialRightConeVertex (F.obj I).left)) = _
        rw [DiagramDecomposition.coneMap_vertex F I]
      have h3 : (DiagramDecomposition.nerveInclusion F).app (op ⦋0⦌) (nerveEquiv.symm I) =
          DiagramDecomposition.vertex F I := rfl
      rw [h1, h2, ← hk]
      exact congrArg (r.app (op ⦋0⦌)) h3.symm
    exact ⟨t, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk hApexEq.symm) ≪≫ eApex⟩⟩
  -- Factor `d` through `F_rep` and pull back along `gRep` to `Bκ`.
  let dF : nerve (SmallSubcomplex K κ) ⟶ F_rep.toSSet :=
    Subcomplex.lift d (by
      rintro deg s ⟨y, rfl⟩
      rw [mem_fullSubcategory_obj]
      intro v
      have hNat := ConcreteCategory.congr_hom (d.naturality v.op) y
      change P_rep (SSet.HomotopyCategory.mk ((d.app deg ≫ P.map v.op) y))
      rw [← hNat]
      exact hdMem _)
  have hdF_ι : dF ≫ F_rep.ι = d := Subcomplex.lift_ι d _
  let dB : nerve (SmallSubcomplex K κ) ⟶ Bκ := dF ≫ gRep
  let : FunctorToTypes.Small.{u} (nerve (SmallSubcomplex K κ)) := small_nerve_smallSubcomplex κ
  have hFilt : IsKappaFiltered (nerve (SmallSubcomplex K κ)) κ :=
    SmallSubcomplex.isKappaFiltered_nerve hκ
  obtain ⟨c', hc'Base, hc'Col⟩ := hCol.exists_colimit hFilt (dB ≫ fκ)
  have hBaseHom :
      AreHomotopic (simplicialRightConeDiagram.app _ ≫ c')
        (simplicialRightConeDiagram.app _ ≫ c) := by
    rw [hc'Base, hcBase]
    change AreHomotopic (dF ≫ (gRep ≫ eRep) ≫ F_rep.ι) d
    rw [← hdF_ι]
    have h1 := (hgRep_hom.comp_right F_rep.ι).comp_left dF
    simpa only [Category.id_comp, Category.assoc] using h1
  obtain ⟨eApex⟩ := nonempty_iso_colimitConeApex_of_areHomotopic_base hc'Col hcCol hBaseHom
  exact ⟨nerve (SmallSubcomplex K κ), inferInstance, hFilt, dB, c', hc'Base, hc'Col,
    ⟨eApex ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hcApexEq)⟩⟩

/-- **HTT Example 5.4.2.7 (presheaves).** For every small simplicial set `A : SSet.{u}`, the
presheaf ∞-category `printedPresheaves A` is accessible. -/
theorem isAccessibleQuasicategory_printedPresheaves (A : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 1} (printedPresheaves A) :=
  ⟨isLocallySmallQuasicategory_printedPresheaves A,
    ⟨Cardinal.aleph0.{u},
      isKappaAccessibleQuasicategory_printedPresheaves A Cardinal.isRegular_aleph0⟩⟩

/-- **HTT Example 5.4.2.7 (spaces, `κ`-accessible form).** For every `u`-small regular cardinal
`κ`, the ∞-category of spaces `spaces.{u}` is `κ`-accessible. -/
theorem isKappaAccessibleQuasicategory_spaces {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} spaces.{u} κ :=
  isKappaAccessibleQuasicategory_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso presheaves.pointIso.hom)
    (isKappaAccessibleQuasicategory_printedPresheaves (Δ[0] : SSet.{u}) hκ)

/-- **HTT Example 5.4.2.7 (spaces).** The ∞-category of spaces `spaces.{u}` is accessible. -/
theorem isAccessibleQuasicategory_spaces :
    IsAccessibleQuasicategory.{u, u + 1} spaces.{u} :=
  ⟨isLocallySmallQuasicategory_spaces,
    ⟨Cardinal.aleph0.{u}, isKappaAccessibleQuasicategory_spaces Cardinal.isRegular_aleph0⟩⟩

/-! ### Section 4: HTT Example 5.5.1.8 & Definition 5.5.0.1 — presentability of spaces and presheaves -/

/-- For every small simplicial set `A : SSet.{u}`, `printedPresheaves A` is presentable in the
sense of HTT Definition 5.5.0.1. -/
theorem isPresentableQuasicategory_printedPresheaves (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1} (printedPresheaves A) :=
  ⟨isAccessibleQuasicategory_printedPresheaves A, admitsSmallColimits_printedPresheaves A⟩

/-- **HTT Example 5.5.1.8.** The ∞-category of spaces `spaces.{u}` is presentable in the sense
of HTT Definition 5.5.0.1. -/
theorem isPresentableQuasicategory_spaces :
    IsPresentableQuasicategory.{u, u + 1} spaces.{u} :=
  ⟨isAccessibleQuasicategory_spaces, admitsSmallColimits_spaces⟩

/-- One-step universe-lifted accessibility for `printedPresheaves A`. -/
theorem isAccessibleQuasicategory_printedPresheaves_ulift (A : SSet.{u}) :
    IsAccessibleQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  (IsAccessibleQuasicategory.ulift_iff.{u, u + 1} (printedPresheaves A)).2
    (isAccessibleQuasicategory_printedPresheaves A)

/-- One-step universe-lifted accessibility for `spaces.{u}`. -/
theorem isAccessibleQuasicategory_spaces_ulift :
    IsAccessibleQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :=
  (IsAccessibleQuasicategory.ulift_iff.{u, u + 1} spaces.{u}).2
    isAccessibleQuasicategory_spaces

/-- One-step universe-lifted presentability for `printedPresheaves A`. -/
theorem isPresentableQuasicategory_printedPresheaves_ulift (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj (printedPresheaves A)) :=
  (IsPresentableQuasicategory.ulift_iff.{u, u + 1} (printedPresheaves A)).2
    (isPresentableQuasicategory_printedPresheaves A)

/-- One-step universe-lifted presentability for `spaces.{u}`. -/
theorem isPresentableQuasicategory_spaces_ulift :
    IsPresentableQuasicategory.{u, u + 2}
      ((SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}) :=
  (IsPresentableQuasicategory.ulift_iff.{u, u + 1} spaces.{u}).2
    isPresentableQuasicategory_spaces

end

end HigherToposTheory
