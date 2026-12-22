module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBisimplicialDiagonal
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerDensityComparison
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerPresheaf
public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerProjectiveSimplicial
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBoundedFrames
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSmallTargets
import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# Unconditional homotopy-dense presheaf presentation for HTT A.3.6.15

For HTT Proposition A.3.6.15 (printed pp. 902–903), we construct the
diagonal frame-closure endofunctor on simplicial presheaves for a small full
diagram closed under an accessible projective cosimplicial resolution.

1. By Ken Brown's lemma in the one-object projective cosimplicial diagram
   model category, evaluating homs into any fibrant target sends degreewise
   weak equivalences between projectively cofibrant cosimplicial frames to
   Kan–Quillen weak equivalences of simplicial sets.
2. Combining this invariance with `bisimplicialDiagonal_map_weakEquivalence`
   shows that the diagonal frame-closure endofunctor preserves projective
   weak equivalences, fixes singular presheaves of fibrant targets up to weak
   equivalence, and inverts the degree-zero frame simplex map at every
   fibrant member of the diagram (by two-out-of-three across a projective
   replacement of the diagonal bicosimplicial frame).
3. Applying `derivedCounit_of_simplexComparison` and uniform small-target
   detection discharges `HomotopyDense`, `HomotopicallySurjective`, and
   `VerticalEdges` unconditionally for any combinatorial model category,
   keeping projective simplicial tensor/cotensor compatibility explicit.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

open ReedyCategory

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory
  projectiveLocallyPresentable smallBoundary

section CosimplicialInvariance

private abbrev UnitCat := Discrete (ULift.{u} Unit)
private abbrev unitObj : UnitCat.{u} := ⟨⟨()⟩⟩
private abbrev CosimpIdx := UnitCat.{u} × SimplexCategory
private abbrev cosimpSect : SimplexCategory ⥤ CosimpIdx.{u} :=
  Prod.sectR unitObj.{u} SimplexCategory

variable {M : Type v} [Category.{u} M]

private def cosimplicialSing (Z : M) : (SimplexCategory ⥤ M)ᵒᵖ ⥤ SSet.{u} where
  obj A :=
    { obj n := ULift.{u} (A.unop.obj n.unop ⟶ Z)
      map α := ↾fun u ↦ ULift.up (A.unop.map α.unop ≫ u.down)
      map_id _ := by
        apply ConcreteCategory.hom_ext
        intro u
        apply ULift.down_injective
        simp
      map_comp _ _ := by
        apply ConcreteCategory.hom_ext
        intro u
        apply ULift.down_injective
        simp }
  map {A₁ A₂} φ :=
    { app n := ↾fun u ↦ ULift.up (φ.unop.app n.unop ≫ u.down)
      naturality _ _ α := by
        apply ConcreteCategory.hom_ext
        intro u
        apply ULift.down_injective
        dsimp
        rw [← Category.assoc, ← Category.assoc, φ.unop.naturality α.unop] }

section Powers

variable [HasProducts.{u} M]

private abbrev cosimpPower (H : SSet.{u}) (Z : M) : CosimpIdx.{u} ⥤ M where
  obj j := ∏ᶜ fun _ : H.obj (op j.2) ↦ Z
  map {j k} f := Pi.lift fun x : H.obj (op k.2) ↦
    Pi.π (fun _ : H.obj (op j.2) ↦ Z) (H.map f.2.op x)
  map_id j := by
    apply Pi.hom_ext
    intro x
    simp
  map_comp f g := by
    apply Pi.hom_ext
    intro x
    simp

private def cosimpRestrict {H₁ H₂ : SSet.{u}} (i : H₁ ⟶ H₂) (Z : M) :
    cosimpPower H₂ Z ⟶ cosimpPower H₁ Z where
  app j := Pi.lift fun x : H₁.obj (op j.2) ↦
    Pi.π (fun _ : H₂.obj (op j.2) ↦ Z) (i.app (op j.2) x)
  naturality j k f := by
    apply Pi.hom_ext
    intro x
    simp [cosimpPower, i.naturality_apply]

private def toCosimpPower (U : CosimpIdx.{u} ⥤ M) {H : SSet.{u}} {Z : M}
    (a : H ⟶ (cosimplicialSing Z).obj (op (cosimpSect.{u} ⋙ U))) :
    U ⟶ cosimpPower H Z where
  app j := Pi.lift fun x : H.obj (op j.2) ↦ (a.app (op j.2) x).down
  naturality {j k} f := by
    rcases j with ⟨⟨⟨⟨⟩⟩⟩, n₁⟩
    rcases k with ⟨⟨⟨⟨⟩⟩⟩, n₂⟩
    rcases f with ⟨f₁, f₂⟩
    obtain rfl : f₁ = 𝟙 unitObj.{u} := Subsingleton.elim _ _
    apply Pi.hom_ext
    intro x
    have hnat : (a.app (op n₁) (H.map f₂.op x)).down =
        U.map (CategoryTheory.Prod.mkHom (𝟙 unitObj.{u}) f₂) ≫ (a.app (op n₂) x).down :=
      congrArg ULift.down (a.naturality_apply f₂.op x)
    simp only [cosimpPower, Category.assoc, limit.lift_π, Fan.mk_π_app]
    exact hnat.symm

private def fromCosimpPower (U : CosimpIdx.{u} ⥤ M) {H : SSet.{u}} {Z : M}
    (z : U ⟶ cosimpPower H Z) :
    H ⟶ (cosimplicialSing Z).obj (op (cosimpSect.{u} ⋙ U)) where
  app n := ↾fun x ↦ ULift.up (z.app (unitObj.{u}, n.unop) ≫ Pi.π _ x)
  naturality n₁ n₂ α := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.down_injective
    have hz := z.naturality (CategoryTheory.Prod.mkHom (𝟙 unitObj.{u}) α.unop)
    have hπ := congrArg (· ≫ Pi.π (fun _ : H.obj n₁ ↦ Z) x) hz
    simp only [cosimpPower, Category.assoc, limit.lift_π, Fan.mk_π_app] at hπ
    exact hπ.symm

private theorem cosimpRestrict_fibration [HasTerminal M] [ModelCategory M]
    {H₁ H₂ : SSet.{u}} (i : H₁ ⟶ H₂) [Mono i] (Z : M) [IsFibrant Z]
    (j : CosimpIdx.{u}) : fibrations M ((cosimpRestrict i Z).app j) := by
  rw [← trivialCofibrations_rlp]
  intro X₁ X₂ f hf
  have hZ : fibrations M (terminal.from Z) :=
    (fibration_iff _).1 ((isFibrant_iff Z).1 inferInstance)
  have : HasLiftingProperty f (terminal.from Z) := hasLiftingProperty_of_wfs _ _ hf hZ
  refine ⟨fun {a b} sq ↦ ?_⟩
  let e : H₁.obj (op j.2) → H₂.obj (op j.2) := i.app (op j.2)
  have he : Function.Injective e :=
    (CategoryTheory.mono_iff_injective (i.app (op j.2))).1 inferInstance
  have aux (t : H₂.obj (op j.2)) :
      ∃ g : X₂ ⟶ Z, f ≫ g = a ≫ Pi.π _ t ∧ ∀ s, e s = t → g = b ≫ Pi.π _ s := by
    by_cases h : ∃ s, e s = t
    · obtain ⟨s, rfl⟩ := h
      have hcomm : f ≫ b ≫ Pi.π (fun _ : H₁.obj (op j.2) ↦ Z) s =
          a ≫ Pi.π (fun _ : H₂.obj (op j.2) ↦ Z) (e s) := by
        have hsq := congrArg (· ≫ Pi.π (fun _ : H₁.obj (op j.2) ↦ Z) s) sq.w
        simpa [cosimpRestrict, Category.assoc, e] using hsq.symm
      exact ⟨b ≫ Pi.π _ s, hcomm, fun s' hs' ↦ congrArg (b ≫ Pi.π _ ·) (he hs').symm⟩
    · let csq : CommSq (a ≫ Pi.π _ t) f (terminal.from Z) (terminal.from X₂) :=
        ⟨terminal.hom_ext _ _⟩
      exact ⟨csq.lift, csq.fac_left, fun s hs ↦ (h ⟨s, hs⟩).elim⟩
  choose l hl hle using aux
  refine ⟨⟨⟨Pi.lift l, ?_, ?_⟩⟩⟩
  · apply Pi.hom_ext
    intro t
    simpa using hl t
  · apply Pi.hom_ext
    intro s
    simpa [cosimpRestrict, e] using hle (e s) s rfl

end Powers

variable [IsLocallyPresentable.{u} M] [ModelCategory M]
  {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]

private theorem cosimplicialSing_map_trivialCofibration
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (Z : M) [IsFibrant Z] {U₁ U₂ : CosimpIdx.{u} ⥤ M} (g : U₁ ⟶ U₂)
    (hg : letI := projectiveDiagramModelCategory CosimpIdx.{u} M I J hI hJ
      trivialCofibrations (CosimpIdx.{u} ⥤ M) g) :
    trivialFibrations SSet.{u} ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} g).op) := by
  let mProj := projectiveDiagramModelCategory CosimpIdx.{u} M I J hI hJ
  obtain ⟨hf, _, _⟩ := projectiveDiagramModelCategory_classes (J := CosimpIdx.{u}) I J hI hJ
  let : HasLimitsOfSize.{u, u} M := hasLimitsOfSize_of_isLocallyPresentable
  rw [← cofibrations_rlp]
  intro H₁ H₂ i hi
  let : Mono i := (modelCategoryQuillen.cofibration_iff i).1 ((cofibration_iff i).2 hi)
  refine ⟨fun {a b} sq ↦ ?_⟩
  let := mProj
  have hcomm : toCosimpPower U₁ b ≫ cosimpRestrict i Z = g ≫ toCosimpPower U₂ a := by
    apply NatTrans.ext
    funext j
    rcases j with ⟨⟨⟨⟨⟩⟩⟩, n⟩
    apply Pi.hom_ext
    intro x
    have heq : (b.app (op n) (i.app (op n) x)).down =
        g.app (unitObj.{u}, n) ≫ (a.app (op n) x).down :=
      (congrArg ULift.down
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op n)) x)).symm
    simp only [cosimpRestrict, toCosimpPower, NatTrans.comp_app, Category.assoc,
      limit.lift_π, Fan.mk_π_app]
    exact heq
  have hfib : fibrations (CosimpIdx.{u} ⥤ M) (cosimpRestrict i Z) := by
    rw [hf]
    exact cosimpRestrict_fibration i Z
  have : HasLiftingProperty g (cosimpRestrict i Z) :=
    hasLiftingProperty_of_wfs _ _ hg hfib
  let dsq : CommSq (toCosimpPower U₁ b) g (cosimpRestrict i Z) (toCosimpPower U₂ a) :=
    ⟨hcomm⟩
  refine ⟨⟨⟨fromCosimpPower U₂ dsq.lift, ?_, ?_⟩⟩⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.down_injective
    have he := congrArg (· ≫ Pi.π (fun _ : H₁.obj n ↦ Z) x)
      (NatTrans.congr_app dsq.fac_right (unitObj.{u}, n.unop))
    simp only [cosimpRestrict, toCosimpPower, NatTrans.comp_app, Category.assoc,
      limit.lift_π, Fan.mk_π_app] at he
    exact he
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply ULift.down_injective
    have he := congrArg (· ≫ Pi.π (fun _ : H₂.obj n ↦ Z) x)
      (NatTrans.congr_app dsq.fac_left (unitObj.{u}, n.unop))
    simp only [toCosimpPower, NatTrans.comp_app, Category.assoc, limit.lift_π] at he
    exact he

private theorem cosimplicialSing_map_weakEquivalence
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (Z : M) [IsFibrant Z] {U₁ U₂ : CosimpIdx.{u} ⥤ M}
    (hU₁ : projectiveCofibrations CosimpIdx.{u} M (initial.to U₁))
    (hU₂ : projectiveCofibrations CosimpIdx.{u} M (initial.to U₂))
    (φ : U₁ ⟶ U₂) (hφ : ∀ j, WeakEquivalence (φ.app j)) :
    WeakEquivalence ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} φ).op) := by
  let mProj := projectiveDiagramModelCategory CosimpIdx.{u} M I J hI hJ
  obtain ⟨_, hw, hco⟩ := projectiveDiagramModelCategory_classes (J := CosimpIdx.{u}) I J hI hJ
  let := mProj
  have hc₁ : IsCofibrant U₁ := (isCofibrant_iff U₁).2 ((cofibration_iff _).2 (hco.symm ▸ hU₁))
  have hc₂ : IsCofibrant U₂ := (isCofibrant_iff U₂).2 ((cofibration_iff _).2 (hco.symm ▸ hU₂))
  have hwφ : WeakEquivalence φ := by
    rw [weakEquivalence_iff, hw]
    exact fun j ↦ (weakEquivalence_iff _).1 (hφ j)
  let fac := Classical.choice (inferInstance : Nonempty (CofibrantBrownFactorization φ))
  have hi : trivialCofibrations (CosimpIdx.{u} ⥤ M) fac.i :=
    (mem_trivialCofibrations_iff _).2 ⟨(cofibration_iff _).2 fac.hi, inferInstance⟩
  have hs : trivialCofibrations (CosimpIdx.{u} ⥤ M) fac.s :=
    (mem_trivialCofibrations_iff _).2 ⟨inferInstance, inferInstance⟩
  have hwi : WeakEquivalence
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.i).op) :=
    (weakEquivalence_iff _).2
      (cosimplicialSing_map_trivialCofibration hI hJ Z fac.i hi).2
  have hws : WeakEquivalence
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.s).op) :=
    (weakEquivalence_iff _).2
      (cosimplicialSing_map_trivialCofibration hI hJ Z fac.s hs).2
  have hsp : (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.p).op ≫
      (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.s).op = 𝟙 _ := by
    rw [← (cosimplicialSing Z).map_comp, ← op_comp, ← Functor.whiskerLeft_comp,
      fac.s_p, Functor.whiskerLeft_id', op_id, (cosimplicialSing Z).map_id]
  have hwp : WeakEquivalence
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.p).op) :=
    (weakEquivalence_postcomp_iff _
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.s).op)).1
      (by rw [hsp]; infer_instance)
  have hfac : (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} φ).op =
      (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.p).op ≫
        (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} fac.i).op := by
    rw [← (cosimplicialSing Z).map_comp, ← op_comp, ← Functor.whiskerLeft_comp, fac.fac]
  rw [hfac]
  infer_instance

private theorem exists_projectiveAccessibleFrames
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M) :
    ∃ (T : M ⥤ CosimpIdx.{u} ⥤ M) (ρT : T ⟶ Functor.const CosimpIdx.{u}),
      let R := T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u}
      (∀ n, (R ⋙ (evaluation _ M).obj n).IsAccessible.{u}) ∧
      (∀ X, projectiveCofibrations CosimpIdx.{u} M (initial.to (T.obj X))) ∧
      (∀ X j, trivialFibrations M ((ρT.app X).app j)) ∧
      ∀ X (n : ℕ), cofibrations M (relativeLatchingMap
        (initial.to (R.obj X)) simplexReedyCategory ⦋n⦌) := by
  let := projectiveDiagram_isLocallyPresentable CosimpIdx.{u} M
  let := projectiveDiagramModelCategory CosimpIdx.{u} M I J hI hJ
  obtain ⟨hf, hw, hco⟩ := projectiveDiagramModelCategory_classes (J := CosimpIdx.{u}) I J hI hJ
  have hk : (projectiveGenerators CosimpIdx.{u} I).rlp =
      trivialFibrations (CosimpIdx.{u} ⥤ M) := by
    rw [projectiveGenerators_rlp, hI]
    unfold trivialFibrations
    rw [hf, hw]
    ext A B p
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  obtain ⟨κ, _, hb⟩ := bound I
  obtain ⟨Q, ρ, _, hc, hp⟩ := bounded_cofReplacement hk (projective_bound CosimpIdx.{u} I hb)
  let T := Functor.const CosimpIdx.{u} (C := M) ⋙ Q
  let ρT : T ⟶ Functor.const CosimpIdx.{u} :=
    Functor.whiskerLeft (Functor.const CosimpIdx.{u} (C := M)) ρ
  refine ⟨T, ρT, fun n ↦ ⟨κ, inferInstance, ?_⟩, fun X ↦ ?_, fun X j ↦ ?_, fun X n ↦ ?_⟩
  · change (T ⋙ (evaluation CosimpIdx.{u} M).obj (cosimpSect.{u}.obj n)).IsCardinalAccessible κ
    unfold T
    infer_instance
  · exact hco.le _ ((cofibration_iff _).1 ((isCofibrant_iff _).1
      (hc ((Functor.const CosimpIdx.{u}).obj X))))
  · have h := hp ((Functor.const CosimpIdx.{u}).obj X)
    rw [← hk, projectiveGenerators_rlp, hI] at h
    exact h j
  · let : HasLimitsOfSize.{u, u} M := hasLimitsOfSize_of_isLocallyPresentable
    have h := (isCofibrant_iff _).1 (hc ((Functor.const CosimpIdx.{u}).obj X))
    exact relativeLatching_of_projective (T.obj X) (hco.le _ ((cofibration_iff _).1 h))
      unitObj.{u} n

end CosimplicialInvariance

section DiagonalComparison

variable {M : Type v} [Category.{u} M] [IsLocallyPresentable.{u} M] [ModelCategory M]
  {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]
  {C : Type u} [SmallCategory C]

private theorem simplexMap_app_eq {P : Cᵒᵖ ⥤ SSet.{u}} {a d : C} {n m : SimplexCategory}
    (x : (P.obj (op a)).obj (op n))
    (g : (((representableFrame C).obj (a, n)).obj (op d)).obj (op m)) :
    (((simplexMap (P := P) x).app (op d)).app (op m)) g =
      ((P.obj (op d)).map g.down.2.op) (((P.map g.down.1.op).app (op n)) x) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app ((flatten C).functor.map_preimage
      ((flatten C).counitIso.hom.app (uliftYoneda.{u}.obj (a, n)) ≫ uliftYonedaEquiv.symm x))
      (op (d, m))) g
  refine h.trans ?_
  dsimp [flatten, prodOpEquiv, CategoryTheory.Equivalence.trans,
    CategoryTheory.Equivalence.congrLeft, CategoryTheory.Equivalence.symm,
    CategoryTheory.Equivalence.invFunIdAssoc, uliftYonedaEquiv]
  simp only [Category.id_comp]
  rfl

open CategoryTheory.Prod in
/-- On any small full diagram closed under a projective cosimplicial resolution,
the derived counit is a weak equivalence at every fibrant member of the diagram. -/
private theorem derivedCounit_of_frameClosed
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (T : M ⥤ CosimpIdx.{u} ⥤ M) (ρT : T ⟶ Functor.const CosimpIdx.{u})
    (hT : ∀ X, projectiveCofibrations CosimpIdx.{u} M (initial.to (T.obj X)))
    (hρ : ∀ X j, trivialFibrations M ((ρT.app X).app j))
    (Y : C ⥤ M) [Y.Full] [Y.Faithful]
    (π : Functor.uncurry.obj (Y ⋙ (T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u})) ⟶
      CategoryTheory.Prod.fst _ _ ⋙ Y)
    (hπ_eq : ∀ j, π.app j = (ρT.app (Y.obj j.1)).app (unitObj.{u}, j.2))
    (q : IsQuillenAdjunction (adjunction
      (Functor.uncurry.obj (Y ⋙ (T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u})))))
    (hcl : ∀ j : C × SimplexCategory, ∃ d : C, Y.obj d =
      (Functor.uncurry.obj (Y ⋙ (T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u}))).obj j)
    (a : C) [IsFibrant (Y.obj a)]
    {P : Cᵒᵖ ⥤ SSet.{u}} [IsCofibrant P]
    (p : P ⟶ (singular (Functor.uncurry.obj
      (Y ⋙ (T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u})))).obj (Y.obj a))
    (hp : trivialFibrations _ p) :
    WeakEquivalence (derivedCounit (Functor.uncurry.obj
      (Y ⋙ (T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u}))) p) := by
  let R : M ⥤ SimplexCategory ⥤ M := T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u}
  let F : C × SimplexCategory ⥤ M := Functor.uncurry.obj (Y ⋙ R)
  let φObj (j : C × SimplexCategory) : C := (hcl j).choose
  have hφObj (j : C × SimplexCategory) : Y.obj (φObj j) = F.obj j := (hcl j).choose_spec
  let eφ (j : C × SimplexCategory) : Y.obj (φObj j) ≅ F.obj j := eqToIso (hφObj j)
  let Φ : C × SimplexCategory ⥤ C :=
    { obj := φObj
      map {j k} f := Y.preimage ((eφ j).hom ≫ F.map f ≫ (eφ k).inv)
      map_id j := Y.map_injective (by
        rw [Y.map_preimage, Y.map_id, F.map_id, Category.id_comp, Iso.hom_inv_id])
      map_comp {j k l} f g := Y.map_injective (by
        rw [Y.map_comp, Y.map_preimage, Y.map_preimage, Y.map_preimage, F.map_comp]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]) }
  let ϖ : Φ ⟶ CategoryTheory.Prod.fst C SimplexCategory :=
    { app j := Y.preimage ((eφ j).hom ≫ π.app j)
      naturality {j k} f := Y.map_injective (by
        dsimp [Φ]
        rw [Y.map_comp, Y.map_comp, Y.map_preimage, Y.map_preimage, Y.map_preimage]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact congrArg ((eφ j).hom ≫ ·) (π.naturality f)) }
  let Φc : C ⥤ SimplexCategory ⥤ C := Functor.curry.obj Φ
  let Tdiag : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u}) :=
    { obj U :=
        { obj c := bisimplicialDiagonal.obj ((Φc.obj c.unop).op ⋙ U)
          map g := bisimplicialDiagonal.map
            (Functor.whiskerRight (NatTrans.op (Φc.map g.unop)) U)
          map_id c := by
            rw [unop_id, Φc.map_id, NatTrans.op_id, Functor.whiskerRight_id',
              bisimplicialDiagonal.map_id]
          map_comp g₁ g₂ := by
            rw [unop_comp, Φc.map_comp, NatTrans.op_comp, Functor.whiskerRight_comp,
              bisimplicialDiagonal.map_comp] }
      map f :=
        { app c := bisimplicialDiagonal.map (Functor.whiskerLeft (Φc.obj c.unop).op f)
          naturality {c₁ c₂} g := by
            rw [← bisimplicialDiagonal.map_comp, ← bisimplicialDiagonal.map_comp]
            congr 1
            apply NatTrans.ext
            funext m
            exact f.naturality ((Φc.map g.unop).app m.unop).op }
      map_id U := by
        apply NatTrans.ext
        funext c
        dsimp
        exact bisimplicialDiagonal.map_id _
      map_comp f₁ f₂ := by
        apply NatTrans.ext
        funext c
        dsimp
        exact bisimplicialDiagonal.map_comp _ _ }
  let ηBisimp (U : Cᵒᵖ ⥤ SSet.{u}) (c : C) :
      (Functor.const SimplexCategoryᵒᵖ).obj (U.obj (op c)) ⟶ (Φc.obj c).op ⋙ U :=
    { app m := U.map (ϖ.app (c, m.unop)).op
      naturality {m₁ m₂} α := by
        change 𝟙 _ ≫ U.map (ϖ.app (c, m₂.unop)).op =
          U.map (ϖ.app (c, m₁.unop)).op ≫ U.map ((Φc.obj c).map α.unop).op
        rw [Category.id_comp, ← U.map_comp, ← op_comp]
        have hnat := ϖ.naturality (mkHom (𝟙 c) α.unop)
        have hfst : ((CategoryTheory.Prod.fst C SimplexCategory).map (mkHom (𝟙 c) α.unop)) =
            𝟙 c := rfl
        erw [hfst, Category.comp_id] at hnat
        exact congrArg (fun k ↦ U.map k.op) hnat.symm }
  let η : 𝟭 (Cᵒᵖ ⥤ SSet.{u}) ⟶ Tdiag :=
    { app U :=
        { app c := bisimplicialDiagonal.map (ηBisimp U c.unop)
          naturality {c₁ c₂} g := by
            change U.map g ≫ bisimplicialDiagonal.map (ηBisimp U c₂.unop) =
              bisimplicialDiagonal.map (ηBisimp U c₁.unop) ≫
                bisimplicialDiagonal.map (Functor.whiskerRight (NatTrans.op (Φc.map g.unop)) U)
            have hconst : U.map g =
                bisimplicialDiagonal.map ((Functor.const SimplexCategoryᵒᵖ).map (U.map g)) := rfl
            erw [hconst, ← bisimplicialDiagonal.map_comp, ← bisimplicialDiagonal.map_comp]
            congr 1
            apply NatTrans.ext
            funext m
            change U.map g ≫ U.map (ϖ.app (c₂.unop, m.unop)).op =
              U.map (ϖ.app (c₁.unop, m.unop)).op ≫ U.map ((Φc.map g.unop).app m.unop).op
            rw [← U.map_comp, ← U.map_comp, ← Quiver.Hom.op_unop g, ← op_comp, ← op_comp]
            have hnat := ϖ.naturality (mkHom g.unop (𝟙 m.unop))
            exact congrArg (fun k ↦ U.map k.op) hnat.symm }
      naturality {U₁ U₂} f := by
        apply NatTrans.ext
        funext c
        change f.app c ≫ bisimplicialDiagonal.map (ηBisimp U₂ c.unop) =
          bisimplicialDiagonal.map (ηBisimp U₁ c.unop) ≫
            bisimplicialDiagonal.map (Functor.whiskerLeft (Φc.obj c.unop).op f)
        have hconst : f.app c =
            bisimplicialDiagonal.map ((Functor.const SimplexCategoryᵒᵖ).map (f.app c)) := rfl
        erw [hconst, ← bisimplicialDiagonal.map_comp, ← bisimplicialDiagonal.map_comp]
        congr 1
        apply NatTrans.ext
        funext m
        exact (f.naturality (ϖ.app (c.unop, m.unop)).op).symm }
  have ht : ∀ ⦃U₁ U₂ : Cᵒᵖ ⥤ SSet.{u}⦄ (f : U₁ ⟶ U₂),
      WeakEquivalence f → WeakEquivalence (Tdiag.map f) := by
    intro U₁ U₂ f hf
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences] at hf ⊢
    intro c
    apply (weakEquivalence_iff _).1
    apply bisimplicialDiagonal_map_weakEquivalence
    intro m
    exact (weakEquivalence_iff _).2 (hf (op (Φ.obj (c.unop, m.unop))))
  have hT_we : ∀ {X₁ X₂ : M} (g : X₁ ⟶ X₂), WeakEquivalence g →
      ∀ k : CosimpIdx.{u}, WeakEquivalence ((T.map g).app k) := by
    intro X₁ X₂ g hg k
    have hcomm : (T.map g).app k ≫ (ρT.app X₂).app k = (ρT.app X₁).app k ≫ g :=
      NatTrans.congr_app (ρT.naturality g) k
    have h₁ : WeakEquivalence ((ρT.app X₁).app k) :=
      (weakEquivalence_iff _).2 (hρ X₁ k).2
    have h₂ : WeakEquivalence ((ρT.app X₂).app k) :=
      (weakEquivalence_iff _).2 (hρ X₂ k).2
    exact (weakEquivalence_postcomp_iff _ ((ρT.app X₂).app k)).1
      (by rw [hcomm]; infer_instance)
  let singIso (Z : M) (d : C) :
      ((singular F).obj Z).obj (op d) ≅
        (cosimplicialSing Z).obj (op (cosimpSect.{u} ⋙ T.obj (Y.obj d))) :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {n₁ n₂} α ↦ by
      apply ConcreteCategory.hom_ext
      intro u
      apply ULift.down_injective
      have hFα : F.map (mkHom (𝟙 d) α.unop) = (R.obj (Y.obj d)).map α.unop := by
        unfold F
        rw [Functor.uncurry_obj_map]
        change (R.map (Y.map (𝟙 d))).app n₂.unop ≫ (R.obj (Y.obj d)).map α.unop = _
        rw [Y.map_id, R.map_id, NatTrans.id_app, Category.id_comp]
      change F.map (mkHom (𝟙 d) α.unop) ≫ u.down =
        (R.obj (Y.obj d)).map α.unop ≫ u.down
      rw [hFα]
  have singMap_eq (Z : M) {d₁ d₂ : C} (g : d₁ ⟶ d₂) :
      (singIso Z d₂).inv ≫ ((singular F).obj Z).map g.op ≫ (singIso Z d₁).hom =
        (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} (T.map (Y.map g))).op := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro u
    apply ULift.down_injective
    have hFg : F.map (mkHom g (𝟙 n.unop)) = (R.map (Y.map g)).app n.unop := by
      unfold F
      rw [Functor.uncurry_obj_map]
      change (R.map (Y.map g)).app n.unop ≫ (R.obj (Y.obj d₂)).map (𝟙 n.unop) = _
      rw [(R.obj (Y.obj d₂)).map_id, Category.comp_id]
    change F.map (mkHom g (𝟙 n.unop)) ≫ u.down =
      (R.map (Y.map g)).app n.unop ≫ u.down
    rw [hFg]
  have hη : ∀ (Z : M), IsFibrant Z → WeakEquivalence (η.app ((singular F).obj Z)) := by
    intro Z hZ
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences]
    intro c
    apply (weakEquivalence_iff _).1
    apply bisimplicialDiagonal_map_weakEquivalence
    intro m
    have hg_we : WeakEquivalence (Y.map (ϖ.app (c.unop, m.unop))) := by
      dsimp [ϖ]
      rw [Y.map_preimage]
      have hπ_we : WeakEquivalence (π.app (c.unop, m.unop)) :=
        (weakEquivalence_iff _).2 (by rw [hπ_eq]; exact (hρ _ _).2)
      infer_instance
    have hcosimp : WeakEquivalence
        ((cosimplicialSing Z).map
          (Functor.whiskerLeft cosimpSect.{u} (T.map (Y.map (ϖ.app (c.unop, m.unop))))).op) :=
      cosimplicialSing_map_weakEquivalence hI hJ Z (hT _) (hT _) _
        (hT_we _ hg_we)
    have hiso : Arrow.mk (((singular F).obj Z).map (ϖ.app (c.unop, m.unop)).op) ≅
        Arrow.mk ((cosimplicialSing Z).map
          (Functor.whiskerLeft cosimpSect.{u} (T.map (Y.map (ϖ.app (c.unop, m.unop))))).op) :=
      Arrow.isoMk (singIso Z c.unop) (singIso Z (Φ.obj (c.unop, m.unop)))
        (by rw [← singMap_eq]; simp)
    exact (weakEquivalence_iff _).2
      (((weakEquivalences SSet.{u}).arrow_mk_iso_iff hiso).2
        ((weakEquivalence_iff _).1 hcosimp))
  let Z := Y.obj a
  let x₀ : F.obj (a, ⦋0⦌) ⟶ Z := π.app (a, ⦋0⦌)
  have hx₀ : WeakEquivalence x₀ :=
    (weakEquivalence_iff _).2 (by dsimp [x₀]; rw [hπ_eq]; exact (hρ _ _).2)
  let j₀ := simplexMap (P := (singular F).obj Z) (c := a) (n := ⦋0⦌) (ULift.up x₀)
  refine derivedCounit_of_simplexComparison F q Tdiag η ht hη x₀ hx₀ ?_ p hp
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_weakEquivalences]
  intro c
  apply (weakEquivalence_iff _).1
  let X₀ := Y.obj c.unop
  let diagD : CosimpIdx.{u} ⥤ M :=
    { obj k := (R.obj ((R.obj X₀).obj k.2)).obj k.2
      map {k₁ k₂} f :=
        (R.map ((R.obj X₀).map f.2)).app k₁.2 ≫ (R.obj ((R.obj X₀).obj k₂.2)).map f.2
      map_id k := by
        change (R.map ((R.obj X₀).map (𝟙 k.2))).app k.2 ≫
          (R.obj ((R.obj X₀).obj k.2)).map (𝟙 k.2) = 𝟙 _
        rw [(R.obj X₀).map_id, R.map_id, NatTrans.id_app,
          (R.obj ((R.obj X₀).obj k.2)).map_id, Category.id_comp]
      map_comp {k₁ k₂ k₃} f g := by
        change (R.map ((R.obj X₀).map (f.2 ≫ g.2))).app k₁.2 ≫
          (R.obj ((R.obj X₀).obj k₃.2)).map (f.2 ≫ g.2) =
          ((R.map ((R.obj X₀).map f.2)).app k₁.2 ≫ (R.obj ((R.obj X₀).obj k₂.2)).map f.2) ≫
            ((R.map ((R.obj X₀).map g.2)).app k₂.2 ≫ (R.obj ((R.obj X₀).obj k₃.2)).map g.2)
        rw [(R.obj X₀).map_comp, R.map_comp, (R.obj ((R.obj X₀).obj k₃.2)).map_comp,
          NatTrans.comp_app]
        simp only [Category.assoc]
        congr 1
        rw [← Category.assoc, ((R.map ((R.obj X₀).map g.2)).naturality f.2).symm, Category.assoc] }
  let p₁ : diagD ⟶ T.obj X₀ :=
    { app k := (ρT.app ((R.obj X₀).obj k.2)).app (unitObj.{u}, k.2)
      naturality {k₁ k₂} f := by
        rcases k₁ with ⟨⟨⟨⟨⟩⟩⟩, n₁⟩
        rcases k₂ with ⟨⟨⟨⟨⟩⟩⟩, n₂⟩
        rcases f with ⟨f₁, f₂⟩
        obtain rfl : f₁ = 𝟙 unitObj.{u} := Subsingleton.elim _ _
        change ((R.map ((R.obj X₀).map f₂)).app n₁ ≫ (R.obj ((R.obj X₀).obj n₂)).map f₂) ≫
          (ρT.app ((R.obj X₀).obj n₂)).app (unitObj.{u}, n₂) =
          (ρT.app ((R.obj X₀).obj n₁)).app (unitObj.{u}, n₁) ≫
            (T.obj X₀).map (mkHom (𝟙 unitObj.{u}) f₂)
        erw [Category.assoc]
        have h₁ := (ρT.app ((R.obj X₀).obj n₂)).naturality
          (mkHom (𝟙 unitObj.{u}) f₂ : (unitObj.{u}, n₁) ⟶ (unitObj.{u}, n₂))
        erw [Category.comp_id] at h₁
        erw [h₁]
        exact NatTrans.congr_app (ρT.naturality ((R.obj X₀).map f₂)) (unitObj.{u}, n₁) }
  let p₂ : diagD ⟶ T.obj X₀ :=
    { app k := (T.map ((ρT.app X₀).app (unitObj.{u}, k.2))).app (unitObj.{u}, k.2)
      naturality {k₁ k₂} f := by
        rcases k₁ with ⟨⟨⟨⟨⟩⟩⟩, n₁⟩
        rcases k₂ with ⟨⟨⟨⟨⟩⟩⟩, n₂⟩
        rcases f with ⟨f₁, f₂⟩
        obtain rfl : f₁ = 𝟙 unitObj.{u} := Subsingleton.elim _ _
        change ((R.map ((R.obj X₀).map f₂)).app n₁ ≫ (R.obj ((R.obj X₀).obj n₂)).map f₂) ≫
          (T.map ((ρT.app X₀).app (unitObj.{u}, n₂))).app (unitObj.{u}, n₂) =
          (T.map ((ρT.app X₀).app (unitObj.{u}, n₁))).app (unitObj.{u}, n₁) ≫
            (T.obj X₀).map (mkHom (𝟙 unitObj.{u}) f₂)
        erw [Category.assoc]
        have h₁ := (T.map ((ρT.app X₀).app (unitObj.{u}, n₂))).naturality
          (mkHom (𝟙 unitObj.{u}) f₂ : (unitObj.{u}, n₁) ⟶ (unitObj.{u}, n₂))
        erw [h₁, ← Category.assoc]
        change ((T.map ((T.obj X₀).map (mkHom (𝟙 unitObj.{u}) f₂))).app (unitObj.{u}, n₁) ≫
          (T.map ((ρT.app X₀).app (unitObj.{u}, n₂))).app (unitObj.{u}, n₁)) ≫
            (T.obj X₀).map (mkHom (𝟙 unitObj.{u}) f₂) = _
        rw [← NatTrans.comp_app, ← T.map_comp]
        have h₂ := (ρT.app X₀).naturality
          (mkHom (𝟙 unitObj.{u}) f₂ : (unitObj.{u}, n₁) ⟶ (unitObj.{u}, n₂))
        erw [Category.comp_id] at h₂
        erw [h₂] }
  let targetHom (n : SimplexCategory) :
      diagD.obj (unitObj.{u}, n) ⟶ F.obj (Φ.obj (c.unop, n), n) :=
    (R.map (eφ (c.unop, n)).inv).app n
  let targetInv (n : SimplexCategory) :
      F.obj (Φ.obj (c.unop, n), n) ⟶ diagD.obj (unitObj.{u}, n) :=
    (R.map (eφ (c.unop, n)).hom).app n
  have target_hom_inv (n : SimplexCategory) : targetHom n ≫ targetInv n = 𝟙 _ := by
    change (R.map (eφ (c.unop, n)).inv).app n ≫ (R.map (eφ (c.unop, n)).hom).app n = 𝟙 _
    rw [← NatTrans.comp_app, ← R.map_comp, Iso.inv_hom_id, R.map_id, NatTrans.id_app]
  have target_inv_hom (n : SimplexCategory) : targetInv n ≫ targetHom n = 𝟙 _ := by
    change (R.map (eφ (c.unop, n)).hom).app n ≫ (R.map (eφ (c.unop, n)).inv).app n = 𝟙 _
    rw [← NatTrans.comp_app, ← R.map_comp, Iso.hom_inv_id, R.map_id, NatTrans.id_app]
  let targetIso : (Tdiag.obj ((singular F).obj Z)).obj c ≅
      (cosimplicialSing Z).obj (op (cosimpSect.{u} ⋙ diagD)) :=
    NatIso.ofComponents
      (fun n ↦
        { hom := ↾fun u ↦ ULift.up (targetHom n.unop ≫ u.down)
          inv := ↾fun u ↦ ULift.up (targetInv n.unop ≫ u.down)
          hom_inv_id := by
            apply ConcreteCategory.hom_ext
            intro u
            apply ULift.down_injective
            change targetInv n.unop ≫ targetHom n.unop ≫ u.down = u.down
            rw [← Category.assoc, target_inv_hom, Category.id_comp]
          inv_hom_id := by
            apply ConcreteCategory.hom_ext
            intro u
            apply ULift.down_injective
            change targetHom n.unop ≫ targetInv n.unop ≫ u.down = u.down
            erw [← Category.assoc, target_hom_inv, Category.id_comp] })
      (fun {n₁ n₂} α ↦ by
        apply ConcreteCategory.hom_ext
        intro u
        apply ULift.down_injective
        have hdiagMap : (((Tdiag.obj ((singular F).obj Z)).obj c).map α u).down =
            (R.map (Y.map (Φ.map (mkHom (𝟙 c.unop) α.unop)))).app n₂.unop ≫
              (R.obj (Y.obj (Φ.obj (c.unop, n₁.unop)))).map α.unop ≫ u.down := by
          have hstep : (((Tdiag.obj ((singular F).obj Z)).obj c).map α u).down =
              F.map (mkHom (𝟙 (Φ.obj (c.unop, n₂.unop))) α.unop) ≫
                F.map (mkHom (Φ.map (mkHom (𝟙 c.unop) α.unop)) (𝟙 n₁.unop)) ≫ u.down := rfl
          rw [hstep, ← F.map_comp_assoc]
          have hprod : mkHom (𝟙 (Φ.obj (c.unop, n₂.unop))) α.unop ≫
              mkHom (Φ.map (mkHom (𝟙 c.unop) α.unop)) (𝟙 n₁.unop) =
              mkHom (Φ.map (mkHom (𝟙 c.unop) α.unop)) α.unop := by
            ext <;> simp
          rw [hprod]
          unfold F
          rw [Functor.uncurry_obj_map, Category.assoc]
          rfl
        change targetHom n₂.unop ≫ (((Tdiag.obj ((singular F).obj Z)).obj c).map α u).down =
          ((R.map ((R.obj X₀).map α.unop)).app n₂.unop ≫
            (R.obj ((R.obj X₀).obj n₁.unop)).map α.unop) ≫ targetHom n₁.unop ≫ u.down
        rw [hdiagMap]
        change (R.map (eφ (c.unop, n₂.unop)).inv).app n₂.unop ≫
          (R.map (Y.map (Y.preimage ((eφ (c.unop, n₂.unop)).hom ≫
            F.map (mkHom (𝟙 c.unop) α.unop) ≫ (eφ (c.unop, n₁.unop)).inv)))).app n₂.unop ≫
          (R.obj (Y.obj (Φ.obj (c.unop, n₁.unop)))).map α.unop ≫ u.down = _
        rw [Y.map_preimage]
        have hFmap : F.map (mkHom (𝟙 c.unop) α.unop) = (R.obj X₀).map α.unop := by
          unfold F
          rw [Functor.uncurry_obj_map]
          change (R.map (Y.map (𝟙 c.unop))).app n₂.unop ≫ (R.obj X₀).map α.unop = _
          rw [Y.map_id, R.map_id, NatTrans.id_app, Category.id_comp]
        rw [hFmap, R.map_comp, R.map_comp, NatTrans.comp_app, NatTrans.comp_app]
        simp only [← Category.assoc]
        congr 1
        rw [← NatTrans.comp_app, ← R.map_comp, Iso.inv_hom_id, R.map_id, NatTrans.id_app,
          Category.id_comp, Category.assoc, Category.assoc]
        exact (congrArg ((R.map ((R.obj X₀).map α.unop)).app n₂.unop ≫ ·)
          ((R.map (eφ (c.unop, n₁.unop)).inv).naturality α.unop)).symm)
  have hp₂_conj : (singIso Z c.unop).inv ≫
      (η.app ((singular F).obj Z)).app c ≫ targetIso.hom =
      (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₂).op := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro u
    apply ULift.down_injective
    have hFϖ : F.map (mkHom (ϖ.app (c.unop, n.unop)) (𝟙 n.unop)) =
        (R.map (Y.map (ϖ.app (c.unop, n.unop)))).app n.unop := by
      unfold F
      rw [Functor.uncurry_obj_map]
      change (R.map (Y.map (ϖ.app (c.unop, n.unop)))).app n.unop ≫
        (R.obj X₀).map (𝟙 n.unop) = _
      rw [(R.obj X₀).map_id]
      erw [Category.comp_id]
    change targetHom n.unop ≫ F.map (mkHom (ϖ.app (c.unop, n.unop)) (𝟙 n.unop)) ≫ u.down =
      (T.map ((ρT.app X₀).app (unitObj.{u}, n.unop))).app (unitObj.{u}, n.unop) ≫ u.down
    rw [hFϖ]
    have hYϖ : Y.map (ϖ.app (c.unop, n.unop)) =
        (eφ (c.unop, n.unop)).hom ≫ π.app (c.unop, n.unop) := Y.map_preimage _
    rw [hYϖ, R.map_comp, NatTrans.comp_app]
    erw [Category.assoc, ← Category.assoc (targetHom n.unop), target_hom_inv,
      Category.id_comp, hπ_eq]
    rfl
  have hη_c : WeakEquivalence ((η.app ((singular F).obj Z)).app c) := by
    have h := (weakEquivalence_iff _).1 (hη Z inferInstance)
    rw [projectiveKanQuillenModelCategory_weakEquivalences] at h
    exact (weakEquivalence_iff _).2 (h c)
  have hp₂_we : WeakEquivalence
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₂).op) := by
    rw [← hp₂_conj]
    infer_instance
  let repToSing (n : SimplexCategory)
      (g : ((Φ.obj (c.unop, n), n) ⟶ (a, ⦋0⦌))) : (R.obj X₀).obj n ⟶ Z :=
    (eφ (c.unop, n)).inv ≫ Y.map g.1
  let singToRep (n : SimplexCategory)
      (u : (R.obj X₀).obj n ⟶ Z) : ((Φ.obj (c.unop, n), n) ⟶ (a, ⦋0⦌)) :=
    mkHom (Y.preimage ((eφ (c.unop, n)).hom ≫ u)) (SimplexCategory.isTerminalZero.from n)
  let repIso : (Tdiag.obj ((representableFrame C).obj (a, ⦋0⦌))).obj c ≅
      (cosimplicialSing Z).obj (op (cosimpSect.{u} ⋙ T.obj X₀)) :=
    NatIso.ofComponents
      (fun n ↦
        { hom := ↾fun g ↦ ULift.up (repToSing n.unop g.down)
          inv := ↾fun u ↦ ULift.up (singToRep n.unop u.down)
          hom_inv_id := by
            apply ConcreteCategory.hom_ext
            intro g
            apply ULift.down_injective
            change singToRep n.unop (repToSing n.unop g.down) = g.down
            apply CategoryTheory.Prod.hom_ext
            · apply Y.map_injective
              change Y.map (Y.preimage ((eφ (c.unop, n.unop)).hom ≫
                (eφ (c.unop, n.unop)).inv ≫ Y.map g.down.1)) = Y.map g.down.1
              rw [Y.map_preimage, Iso.hom_inv_id_assoc]
            · exact SimplexCategory.isTerminalZero.hom_ext _ _
          inv_hom_id := by
            apply ConcreteCategory.hom_ext
            intro u
            apply ULift.down_injective
            change repToSing n.unop (singToRep n.unop u.down) = u.down
            change (eφ (c.unop, n.unop)).inv ≫
              Y.map (Y.preimage ((eφ (c.unop, n.unop)).hom ≫ u.down)) = u.down
            rw [Y.map_preimage, Iso.inv_hom_id_assoc] })
      (fun {n₁ n₂} α ↦ by
        apply ConcreteCategory.hom_ext
        intro g
        apply ULift.down_injective
        have hg_map : (((Tdiag.obj ((representableFrame C).obj (a, ⦋0⦌))).obj c).map α g).down.1 =
            Φ.map (mkHom (𝟙 c.unop) α.unop) ≫ g.down.1 := by
          dsimp [Tdiag, bisimplicialDiagonal, representableFrame, flatten, prodOpEquiv,
            CategoryTheory.Equivalence.trans, CategoryTheory.Equivalence.congrLeft,
            CategoryTheory.Equivalence.symm, uliftYoneda]
          simp
          rfl
        change repToSing n₂.unop
            (((Tdiag.obj ((representableFrame C).obj (a, ⦋0⦌))).obj c).map α g).down =
          (R.obj X₀).map α.unop ≫ repToSing n₁.unop g.down
        dsimp only [repToSing]
        rw [hg_map]
        have hYΦ : Y.map (Φ.map (mkHom (𝟙 c.unop) α.unop)) =
            (eφ (c.unop, n₂.unop)).hom ≫ F.map (mkHom (𝟙 c.unop) α.unop) ≫
              (eφ (c.unop, n₁.unop)).inv := Y.map_preimage _
        have hFmap : F.map (mkHom (𝟙 c.unop) α.unop) = (R.obj X₀).map α.unop := by
          unfold F
          rw [Functor.uncurry_obj_map]
          change (R.map (Y.map (𝟙 c.unop))).app n₂.unop ≫ (R.obj X₀).map α.unop = _
          rw [Y.map_id, R.map_id, NatTrans.id_app, Category.id_comp]
        rw [Y.map_comp, hYΦ, hFmap]
        simp only [Category.assoc, Iso.inv_hom_id_assoc])
  have hp₁_conj : repIso.inv ≫ (Tdiag.map j₀).app c ≫ targetIso.hom =
      (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₁).op := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro u
    apply ULift.down_injective
    let g_n : (Φ.obj (c.unop, n.unop), n.unop) ⟶ (a, ⦋0⦌) := singToRep n.unop u.down
    have hsimp := congrArg ULift.down (simplexMap_app_eq (P := (singular F).obj Z)
      (d := Φ.obj (c.unop, n.unop)) (m := n.unop) (ULift.up x₀) (ULift.up g_n))
    have hrhs : ((((singular F).obj Z).obj (op (Φ.obj (c.unop, n.unop)))).map g_n.2.op
        ((((singular F).obj Z).map g_n.1.op).app (op ⦋0⦌) (ULift.up x₀))).down =
        F.map g_n ≫ π.app (a, ⦋0⦌) := by
      change F.map (mkHom (𝟙 (Φ.obj (c.unop, n.unop))) g_n.2) ≫
        F.map (mkHom g_n.1 (𝟙 ⦋0⦌)) ≫ π.app (a, ⦋0⦌) = _
      rw [← F.map_comp_assoc]
      have hprod : mkHom (𝟙 (Φ.obj (c.unop, n.unop))) g_n.2 ≫ mkHom g_n.1 (𝟙 ⦋0⦌) = g_n := by
        ext <;> simp
      rw [hprod]
    change targetHom n.unop ≫
        ((((simplexMap (P := (singular F).obj Z) (ULift.up x₀)).app
          (op (Φ.obj (c.unop, n.unop)))).app n) (ULift.up g_n)).down =
      (ρT.app ((R.obj X₀).obj n.unop)).app (unitObj.{u}, n.unop) ≫ u.down
    rw [hsimp, hrhs, π.naturality g_n]
    have hYg : Y.map g_n.1 = (eφ (c.unop, n.unop)).hom ≫ u.down := Y.map_preimage _
    change (R.map (eφ (c.unop, n.unop)).inv).app n.unop ≫
      π.app (Φ.obj (c.unop, n.unop), n.unop) ≫ Y.map g_n.1 = _
    rw [hYg, hπ_eq]
    have hnatρ : (R.map (eφ (c.unop, n.unop)).inv).app n.unop ≫
        (ρT.app (Y.obj (Φ.obj (c.unop, n.unop)))).app (unitObj.{u}, n.unop) =
        (ρT.app ((R.obj X₀).obj n.unop)).app (unitObj.{u}, n.unop) ≫
          (eφ (c.unop, n.unop)).inv :=
      NatTrans.congr_app (ρT.naturality (eφ (c.unop, n.unop)).inv) (unitObj.{u}, n.unop)
    erw [← Category.assoc]
    refine (congrArg (· ≫ (eφ (c.unop, n.unop)).hom ≫ u.down) hnatρ).trans ?_
    erw [Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  have hp₁_k (k : CosimpIdx.{u}) : WeakEquivalence (p₁.app k) :=
    (weakEquivalence_iff _).2 (hρ _ _).2
  have hp₂_k (k : CosimpIdx.{u}) : WeakEquivalence (p₂.app k) :=
    hT_we _ ((weakEquivalence_iff _).2 (hρ _ _).2) _
  have hp₁_we : WeakEquivalence
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₁).op) := by
    obtain ⟨E, hEcof', qD, hqD⟩ : ∃ (E : CosimpIdx.{u} ⥤ M),
        projectiveCofibrations CosimpIdx.{u} M (initial.to E) ∧
        ∃ qD : E ⟶ diagD, ∀ k, WeakEquivalence (qD.app k) := by
      let mProj := projectiveDiagramModelCategory CosimpIdx.{u} M I J hI hJ
      obtain ⟨_, hwProj, hcoProj⟩ :=
        projectiveDiagramModelCategory_classes (J := CosimpIdx.{u}) I J hI hJ
      let dE := (by
        letI := mProj
        exact factorizationData (cofibrations (CosimpIdx.{u} ⥤ M))
          (trivialFibrations (CosimpIdx.{u} ⥤ M)) (initial.to diagD))
      have hEc : projectiveCofibrations CosimpIdx.{u} M (initial.to dE.Z) := by
        have heq : initial.to dE.Z = dE.i := initial.hom_ext _ _
        rw [heq, ← hcoProj]
        exact dE.hi
      refine ⟨dE.Z, hEc, dE.p, fun k ↦ ?_⟩
      have hwe := dE.hp.2
      rw [hwProj] at hwe
      exact (weakEquivalence_iff _).2 (hwe k)
    have hqp₂_we : WeakEquivalence
        ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} (qD ≫ p₂)).op) :=
      cosimplicialSing_map_weakEquivalence hI hJ Z hEcof' (hT X₀) (qD ≫ p₂)
        (fun k ↦ by
          change WeakEquivalence (qD.app k ≫ p₂.app k)
          have := hqD k
          infer_instance)
    have hqp₁_we : WeakEquivalence
        ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} (qD ≫ p₁)).op) :=
      cosimplicialSing_map_weakEquivalence hI hJ Z hEcof' (hT X₀) (qD ≫ p₁)
        (fun k ↦ by
          change WeakEquivalence (qD.app k ≫ p₁.app k)
          have := hqD k
          infer_instance)
    have hfac₂ : (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} (qD ≫ p₂)).op =
        (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₂).op ≫
          (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} qD).op := by
      rw [← (cosimplicialSing Z).map_comp, ← op_comp, ← Functor.whiskerLeft_comp]
    have hqD_sing : WeakEquivalence
        ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} qD).op) := by
      rw [hfac₂] at hqp₂_we
      exact (weakEquivalence_precomp_iff
        ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₂).op) _).1 hqp₂_we
    have hfac₁ : (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} (qD ≫ p₁)).op =
        (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₁).op ≫
          (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} qD).op := by
      rw [← (cosimplicialSing Z).map_comp, ← op_comp, ← Functor.whiskerLeft_comp]
    rw [hfac₁] at hqp₁_we
    exact (weakEquivalence_postcomp_iff _
      ((cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} qD).op)).1 hqp₁_we
  have hj₀_eq : (Tdiag.map j₀).app c =
      repIso.hom ≫ (cosimplicialSing Z).map (Functor.whiskerLeft cosimpSect.{u} p₁).op ≫
        targetIso.inv := by
    rw [← hp₁_conj]
    simp [Category.assoc]
  rw [hj₀_eq]
  infer_instance

/-- **Unconditional homotopy-dense presheaf presentation for HTT Proposition A.3.6.15.**
Any small family in a combinatorial model category embeds into a small full
frame-closed diagram whose resolved cosimplicial frames form a homotopically
surjective Quillen adjunction and satisfy vertical-edge extension against
every fibrant target. No enrichment or properness of the target is required. -/
theorem exists_homotopyDensePresentation
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    {β : Type u} (B : β → M) :
    ∃ (C : Type u) (_ : SmallCategory C) (Y : C ⥤ M), Y.Full ∧ Y.Faithful ∧
      (∀ b, ∃ c, Y.obj c = B b) ∧
      ∃ (F : C × SimplexCategory ⥤ M) (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
        (∀ j, trivialFibrations M (π.app j)) ∧ IsQuillenAdjunction (adjunction F) ∧
        (∀ j, ∃ c, Y.obj c = F.obj j) ∧
        HomotopyDense F ∧
        HomotopicallySurjective (projectiveBoundary_rlp C) (adjunction F) ∧
        (∀ (X : M) [IsFibrant X],
          let p := factorizationData (cofibrations _) (trivialFibrations _)
            (initial.to ((singular F).obj X))
          let d := factorizationData (trivialCofibrations _) (fibrations _)
            (derivedCounit F p.p)
          ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  obtain ⟨T, ρT, hr, hT, hρ, hc⟩ := exists_projectiveAccessibleFrames hI hJ
  let R := T ⋙ (Functor.whiskeringLeft _ _ M).obj cosimpSect.{u}
  let ρ : R ⟶ Functor.const SimplexCategory :=
    { app X := Functor.whiskerLeft cosimpSect.{u} (ρT.app X)
      naturality X₁ X₂ f := NatTrans.ext (funext fun n ↦
        NatTrans.congr_app (ρT.naturality f) (unitObj.{u}, n)) }
  obtain ⟨σ, _, hσ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj B)
  let G (n : ULift.{u} SimplexCategory) := R ⋙ (evaluation _ M).obj n.down
  let : ∀ n, (G n).IsAccessible.{u} := fun n ↦ hr n.down
  obtain ⟨κ, _, hk, hg, ι, A, hA, ha, hu⟩ := exists_uniform_densityTargets hI hJ G σ
  have hbB (b : β) : IsCardinalPresentable (B b) κ := by
    let : IsCardinalPresentable (B b) σ := hσ _ ⟨b⟩
    exact isCardinalPresentable_of_le _ hk
  obtain ⟨C, _, Y, hFull, hFaithful, hy, hb, hcl⟩ :=
    frameClosure R (κ := κ) (fun n ↦ hg ⟨n⟩) (Sum.elim B A) (Sum.rec hbB ha)
  let F := Functor.uncurry.obj (Y ⋙ R)
  let π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y :=
    { app j := (ρ.app (Y.obj j.1)).app j.2
      naturality {j k} f := by
        unfold F
        rw [Functor.uncurry_obj_map, Category.assoc]
        change (R.map (Y.map f.1)).app j.2 ≫ (R.obj (Y.obj k.1)).map f.2 ≫ _ = _
        rw [(ρ.app (Y.obj k.1)).naturality f.2, Functor.const_obj_map]
        erw [Category.comp_id]
        exact NatTrans.congr_app (ρ.naturality (Y.map f.1)) j.2 }
  have hπ (j : C × SimplexCategory) : trivialFibrations M (π.app j) :=
    hρ (Y.obj j.1) (unitObj.{u}, j.2)
  have q : IsQuillenAdjunction (adjunction F) := by
    refine isQuillenAdjunction_of_resolution F π
      (fun j ↦ (weakEquivalence_iff _).2 (hπ j).2) ?_
    intro c n
    have e : Prod.sectR c SimplexCategory ⋙ F = R.obj (Y.obj c) := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intro i j f
      change (Functor.uncurry.obj (Y ⋙ R)).map (Prod.mkHom (𝟙 c) f) =
        𝟙 _ ≫ (R.obj (Y.obj c)).map f ≫ 𝟙 _
      simp [Functor.uncurry_obj_map]
    rw [e]
    exact hc _ _
  have hfκ (j : C × SimplexCategory) : IsCardinalPresentable (F.obj j) κ :=
    (hg ⟨j.2⟩).le_inverseImage_isCardinalPresentable _ (hb j.1)
  have hd : HomotopyDense F := by
    apply (hu F hfκ q).2
    intro i
    obtain ⟨a, ea⟩ := hy (.inr i)
    change Y.obj a = A i at ea
    rw [← ea]
    let : IsFibrant (Y.obj a) := by rw [ea]; exact hA i
    let p := factorizationData (cofibrations _) (trivialFibrations _)
      (initial.to ((singular F).obj (Y.obj a)))
    let : IsCofibrant p.Z := (isCofibrant_iff_of_isInitial p.i initialIsInitial).2
      ((cofibration_iff _).2 p.hi)
    exact derivedCounit_of_frameClosed hI hJ T ρT hT hρ Y π (fun _ ↦ rfl)
      q (fun j ↦ hcl j.1 j.2) a p.p p.hp
  refine ⟨C, inferInstance, Y, hFull, hFaithful, fun b ↦ hy (.inl b),
    F, π, hπ, q, fun j ↦ hcl j.1 j.2, hd, (homotopicallySurjective_iff F q).2 hd, ?_⟩
  intro X _ _ _ c _
  exact verticalEdges_of_boundary π c _ (((homotopyDense_iff_positive F q).1 hd).2 X c 0)

/-- Assemble the unconditional homotopy-dense presheaf frames with the
simplicial localization theorem for HTT A.3.6.15 (printed p. 903). Only
simplicial tensor/cotensor compatibility on the unlocalized projective
presheaf category remains an explicit input. -/
theorem exists_duggerPresentation
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M)
    (hSimp : ∀ (C : Type u) [SmallCategory C],
      ∃ (e : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u})),
        letI := e
        ∃ T : SimplicialTensorCotensor (C := Cᵒᵖ ⥤ SSet.{u}), T.IsModelCompatible) :
    ∃ (C : Type u) (sC : SmallCategory C),
      letI := sC
      ∃ (F : C × SimplexCategory ⥤ M)
        (e : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u})),
        letI := e
        let N := Cᵒᵖ ⥤ SSet.{u}
        let W := presentationEquivalences (projectiveBoundary_rlp C) (realization F)
        ∃ (T : SimplicialTensorCotensor (C := N))
          (m : ModelCategory N),
          letI := m
          IsLeftProper N ∧ T.IsModelCompatible ∧
          cofibrations N = projectiveCofibrations Cᵒᵖ SSet.{u} ∧ weakEquivalences N = W ∧
          (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{u}).rlp = trivialFibrations N ∧
          (∃ R : MorphismProperty N, IsSmall.{u} R ∧ R.rlp = fibrations N) ∧
          ∃ q : IsQuillenAdjunction (adjunction F), q.WeakEquivalenceCriterion := by
  obtain ⟨C, sC, Y, _, _, _, F, _, _, q, _, hd, _, _⟩ :=
    exists_homotopyDensePresentation hI hJ (PEmpty.elim : PEmpty.{u + 1} → M)
  let := sC
  obtain ⟨e, T, hT⟩ := hSimp C
  let := e
  obtain ⟨hi, hj⟩ := (isQuillenAdjunction_iff F).1 q
  obtain ⟨m, hp, ht, hc, hw, h⟩ := exists_localizedPresentation F hI hJ T hT hi hj hd
  exact ⟨C, sC, F, e, T, m, hp, ht, hc, hw, h⟩

/-- **Unconditional Dugger presheaf presentation (HTT Proposition A.3.6.15, p. 903).**
Every combinatorial model category `M` is right Quillen equivalent to a left
proper, combinatorial, simplicial localization of the projective Kan–Quillen
model on simplicial presheaves `Cᵒᵖ ⥤ SSet.{u}`, equipped with the standard
end-enrichment and pointwise tensors and cotensors. No enrichment or properness
of `M` is assumed. -/
theorem exists_unconditionalDuggerPresentation
    (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M) :
    ∃ (C : Type u) (sC : SmallCategory C),
      letI := sC
      let N := Cᵒᵖ ⥤ SSet.{u}
      letI : EnrichedOrdinaryCategory SSet.{u} N := projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
      ∃ (F : C × SimplexCategory ⥤ M),
        let W := presentationEquivalences (projectiveBoundary_rlp C) (realization F)
        ∃ (m : ModelCategory N),
          letI := m
          IsLeftProper N ∧ (projectivePresheafTensorCotensor Cᵒᵖ).IsModelCompatible ∧
          IsSimplicialModelCategory.{u} N ∧
          cofibrations N = projectiveCofibrations Cᵒᵖ SSet.{u} ∧ weakEquivalences N = W ∧
          (projectiveGenerators Cᵒᵖ modelCategoryQuillen.I.{u}).rlp = trivialFibrations N ∧
          (∃ R : MorphismProperty N, IsSmall.{u} R ∧ R.rlp = fibrations N) ∧
          ∃ q : IsQuillenAdjunction (adjunction F), q.WeakEquivalenceCriterion := by
  obtain ⟨C, sC, _, _, _, _, F, _, _, q, _, hd, _, _⟩ :=
    exists_homotopyDensePresentation hI hJ (PEmpty.elim : PEmpty.{u + 1} → M)
  let := sC
  let : EnrichedOrdinaryCategory SSet.{u} (Cᵒᵖ ⥤ SSet.{u}) :=
    projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  obtain ⟨hi, hj⟩ := (isQuillenAdjunction_iff F).1 q
  obtain ⟨m, hp, ht, hc, hw, h⟩ := exists_localizedPresentation F hI hJ
    (projectivePresheafTensorCotensor Cᵒᵖ)
    (projectivePresheafTensorCotensor_isModelCompatible Cᵒᵖ) hi hj hd
  exact ⟨C, sC, F, m, hp, ht, ⟨projectivePresheafTensorCotensor Cᵒᵖ, ht⟩, hc, hw, h⟩

end DiagonalComparison

end

end HigherToposTheory.WeakExponentialLimit.Dugger
