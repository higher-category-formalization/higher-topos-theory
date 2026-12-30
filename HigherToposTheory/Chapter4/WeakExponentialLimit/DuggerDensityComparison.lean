module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerBoundedFrames

/-!
# A comparison test on the singular presheaves

For the bounded presentation (HTT p. 903), it is enough to compare a
representable with the singular presheaf of the corresponding diagram
object after a homotopical endofunctor of presheaves. The comparison
itself need not be an objectwise weak equivalence.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open scoped Simplicial

universe u v w s

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

local notation "Q[" A "]" => MorphismProperty.Q (weakEquivalences A)

section Cancellation

variable {A : Type w} [Category.{s} A] [ModelCategory A]
  {M : Type v} [Category.{u} M] [ModelCategory M]
  {L : A ⥤ M} {G : M ⥤ A} {adj : L ⊣ G}

/-- Precomposition with `j` is injective in the homotopy category into
objects on which `η` is a weak equivalence. No idempotence of `T` is needed. -/
private theorem cancel_comparison (T : A ⥤ A) (η : 𝟭 A ⟶ T)
    (ht : (weakEquivalences A).IsInvertedBy (T ⋙ Q[A]))
    {B P Z : A} (j : B ⟶ P) (hj : WeakEquivalence (T.map j))
    (hz : WeakEquivalence (η.app Z)) (a b : Q[A].obj P ⟶ Q[A].obj Z)
    (e : Q[A].map j ≫ a = Q[A].map j ≫ b) : a = b := by
  let H := Localization.lift _ ht Q[A]
  let α := Localization.fac _ ht Q[A]
  let t : 𝟭 _ ⟶ H := Localization.liftNatTrans Q[A] (weakEquivalences A) Q[A]
    (Q[A] ⋙ H) (𝟭 _) H (Functor.whiskerRight η Q[A] ≫ α.inv)
  have hi : IsIso (t.app (Q[A].obj Z)) := by
    simp only [t, Localization.liftNatTrans_app]
    change IsIso (𝟙 _ ≫ (Q[A].map (η.app Z) ≫ α.inv.app Z) ≫ 𝟙 _)
    let := (weakEquivalence_iff_localization_isIso _).1 hz
    infer_instance
  have : IsIso (H.map (Q[A].map j)) :=
    (NatIso.isIso_map_iff α j).2 ((weakEquivalence_iff_localization_isIso _).1 hj)
  have he : H.map a = H.map b := by
    apply (cancel_epi (H.map (Q[A].map j))).1
    rw [← H.map_comp, ← H.map_comp, e]
  apply (cancel_mono (t.app (Q[A].obj Z))).1
  exact (t.naturality a).trans (by rw [he]; exact (t.naturality b).symm)

/-- If a summand of a cofibrant resolution becomes invertible under `T`,
and `T` fixes right-adjoint images of fibrant objects up to weak equivalence,
the realized summand is epic in the homotopy category. Consequently a map
out of the realization which is an equivalence on it is an equivalence. -/
private theorem weakEquivalence_of_comparison (q : IsQuillenAdjunction adj)
    (T : A ⥤ A) (η : 𝟭 A ⟶ T) (ht : (weakEquivalences A).IsInvertedBy (T ⋙ Q[A]))
    (hη : ∀ Z, IsFibrant Z → WeakEquivalence (η.app (G.obj Z)))
    {B P : A} [IsCofibrant P] (j : B ⟶ P) (hj : WeakEquivalence (T.map j))
    {X : M} (r : L.obj P ⟶ X) (hr : WeakEquivalence (L.map j ≫ r)) :
    WeakEquivalence r := by
  let Z := FibrantObject.HoCat.resolutionObj (L.obj P)
  let z := FibrantObject.HoCat.iResolutionObj (L.obj P)
  let i := Q[M].map (L.map j)
  let p := Q[M].map r
  have hi : IsIso (i ≫ p) := by
    unfold i p
    rw [← Functor.map_comp]
    exact (weakEquivalence_iff_localization_isIso _).1 hr
  let s := inv (i ≫ p) ≫ i
  have hs : i ≫ p ≫ s = i := by unfold s; rw [← Category.assoc i, IsIso.hom_inv_id_assoc]
  have cancel (a b : Q[M].obj (L.obj P) ⟶ Q[M].obj Z) (e : i ≫ a = i ≫ b) : a = b := by
    let f := q.leftDerived.map (Q[A].map j)
    have hn : f ≫ q.leftComparison.app P = q.leftComparison.app B ≫ i :=
      q.leftComparison.naturality j
    apply (cancel_epi (q.leftComparison.app P)).1
    apply (q.derivedAdjunction.homEquiv _ _).injective
    apply (cancel_mono (inv (q.rightComparison.app Z))).1
    apply cancel_comparison T η ht j hj (hη Z inferInstance)
    rw [← Category.assoc, ← Category.assoc, ← Adjunction.homEquiv_naturality_left,
      ← Adjunction.homEquiv_naturality_left]
    have he : f ≫ q.leftComparison.app P ≫ a = f ≫ q.leftComparison.app P ≫ b := by
      simp only [← Category.assoc, hn]
      rw [Category.assoc, Category.assoc, e]
    rw [he]
  apply (weakEquivalence_iff_localization_isIso _).2
  refine ⟨s, ?_, ?_⟩
  · have : IsIso (Q[M].map z) := (weakEquivalence_iff_localization_isIso _).1 inferInstance
    apply (cancel_mono (Q[M].map z)).1
    apply cancel
    change i ≫ (p ≫ s) ≫ _ = _
    rw [← Category.assoc, hs, Category.id_comp]
  · exact show s ≫ p = 𝟙 _ by unfold s; rw [Category.assoc, IsIso.inv_hom_id]

end Cancellation

variable {C : Type u} [SmallCategory C] {M : Type v} [Category.{u} M]
  {P : Cᵒᵖ ⥤ SSet.{u}} {c : C} {n : SimplexCategory}

/-- The actual arrow from a representable simplicial presheaf. -/
@[expose] def simplexMap (x : (P.obj (op c)).obj (op n)) :
    (representableFrame C).obj (c, n) ⟶ P :=
  (flatten C).functor.preimage ((flatten C).counitIso.hom.app (uliftYoneda.{u}.obj (c, n)) ≫
    uliftYonedaEquiv.symm x)

theorem simplexMap_comp (x : (P.obj (op c)).obj (op n)) {D : Cᵒᵖ ⥤ SSet.{u}} (p : P ⟶ D) :
    simplexMap (P := P) x ≫ p = simplexMap (P := D) ((p.app (op c)).app (op n) x) := by
  apply (flatten C).functor.map_injective
  unfold simplexMap
  erw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Category.assoc,
    uliftYonedaEquiv_symm_comp]
  rfl

variable (F : C × SimplexCategory ⥤ M) [HasColimits.{u} M]

/-- Realizing the simplex map gives the corresponding leg of the colimit,
up to the canonical Kan extension and flattening isomorphisms. -/
theorem realization_simplexMap (x : (P.obj (op c)).obj (op n)) :
    ∃ e : (realization F).obj ((representableFrame C).obj (c, n)) ≅ F.obj (c, n),
      (realization F).map (simplexMap (P := P) x) =
        e.hom ≫ (realizationCocone F P).ι.app (simplex (P := P) x) := by
  let α := uliftYoneda.{u}.leftKanExtensionUnit F
  let : IsIso α := ((Presheaf.isLeftKanExtension_along_uliftYoneda_iff.{u} α).1
    inferInstance).1
  let L := uliftYoneda.{u}.leftKanExtension F
  let e := (flatten C).counitIso.app (uliftYoneda.{u}.obj (c, n))
  refine ⟨L.mapIso e ≪≫ (asIso (α.app (c, n))).symm, ?_⟩
  change L.map ((flatten C).functor.map (simplexMap (P := P) x)) =
    (L.map e.hom ≫ inv (α.app (c, n))) ≫ α.app (c, n) ≫
      L.map ((uliftYonedaEquiv (X := (c, n)) (F := (flatten C).functor.obj P)).symm x)
  unfold simplexMap
  erw [Functor.map_preimage, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
  rfl

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable [ModelCategory M]

/-- Test just the image of a single simplex, independently of the choice
of projective replacement. For a test target `Y.obj a` one takes `x` to
be the frame augmentation in degree zero at `a`. -/
theorem derivedCounit_of_simplexComparison (q : IsQuillenAdjunction (adjunction F))
    (T : (Cᵒᵖ ⥤ SSet.{u}) ⥤ (Cᵒᵖ ⥤ SSet.{u})) (η : 𝟭 _ ⟶ T)
    (ht : ∀ ⦃U V⦄ (f : U ⟶ V), WeakEquivalence f → WeakEquivalence (T.map f))
    (hη : ∀ Z, IsFibrant Z → WeakEquivalence (η.app ((singular F).obj Z)))
    {X : M} (x : F.obj (c, n) ⟶ X) (hx : WeakEquivalence x)
    (h : WeakEquivalence (T.map (simplexMap (P := (singular F).obj X)
      (c := c) (n := n) (ULift.up x))))
    [IsCofibrant P] (p : P ⟶ (singular F).obj X) (hp : trivialFibrations _ p) :
    WeakEquivalence (derivedCounit F p) := by
  obtain ⟨y, hy⟩ := derivedCounit_lift_frame F p hp c n x
  let j := simplexMap (P := P) y
  have he : (p.app (op c)).app (op n) y = ULift.up x := by
    apply ULift.down_injective
    have e := homEquiv_apply F (derivedCounit F p) (P := P) y
    rw [hy] at e
    unfold derivedCounit at e
    rw [Equiv.apply_symm_apply] at e
    exact e
  have hj : WeakEquivalence (T.map j) := by
    let := ht p ((weakEquivalence_iff p).2 hp.2)
    apply (weakEquivalence_postcomp_iff _ (T.map p)).1
    unfold j
    rw [← T.map_comp, simplexMap_comp, he]
    exact h
  refine weakEquivalence_of_comparison q T η (fun _ _ f hf ↦
    (weakEquivalence_iff_localization_isIso _).1 (ht f ((weakEquivalence_iff _).2 hf)))
    hη j hj _ ?_
  obtain ⟨e, hmap⟩ := realization_simplexMap F (P := P) y
  unfold j
  erw [hmap, Category.assoc, hy, weakEquivalence_precomp_iff]
  exact hx

end

end HigherToposTheory.WeakExponentialLimit.Dugger
