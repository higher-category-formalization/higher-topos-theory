module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSmallTargets
import all HigherToposTheory.Chapter4.WeakExponentialLimit.DuggerSmallTargets
import HigherToposTheory.Chapter1.PerfectModelRecognition

/-!
# A single accessible resolution for all small indexing diagrams

For HTT A.3.6.15, p. 903, first resolve the constant cosimplicial object
functorially in the original model category. This keeps the frame terms
bounded at a single regular cardinal, independently of the small indexing
category on which we later restrict the resolution.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open scoped Simplicial

universe u v

namespace HigherToposTheory.WeakExponentialLimit.Dugger

open ReedyCategory

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

variable {M : Type v} [Category.{u} M] [IsLocallyPresentable.{u} M] [ModelCategory M]
  {I J : MorphismProperty M} [IsSmall.{u} I] [IsSmall.{u} J]

/-- Use a one-object diagram variable so that the projective latching
comparison applies without changing the universe of the hom sets. -/
theorem exists_accessibleFrames (hI : I.rlp = trivialFibrations M) (hJ : J.rlp = fibrations M) :
    ∃ (R : M ⥤ SimplexCategory ⥤ M) (π : R ⟶ Functor.const SimplexCategory),
      (∀ n, (R ⋙ (evaluation _ M).obj n).IsAccessible.{u}) ∧
      (∀ X n, trivialFibrations M ((π.app X).app n)) ∧
      ∀ X (n : ℕ), cofibrations M (relativeLatchingMap
        (initial.to (R.obj X)) simplexReedyCategory ⦋n⦌) := by
  let B := Discrete (ULift.{u} Unit)
  let b : B := ⟨⟨()⟩⟩
  let K := B × SimplexCategory
  let s : SimplexCategory ⥤ K := Prod.sectR b SimplexCategory
  let := projectiveDiagram_isLocallyPresentable K M
  let := projectiveDiagramModelCategory K M I J hI hJ
  obtain ⟨hf, hw, hco⟩ := projectiveDiagramModelCategory_classes (J := K) I J hI hJ
  have hk : (projectiveGenerators K I).rlp = trivialFibrations (K ⥤ M) := by
    rw [projectiveGenerators_rlp, hI]
    unfold trivialFibrations
    rw [hf, hw]
    ext A B p
    exact ⟨fun h ↦ ⟨fun j ↦ (h j).1, fun j ↦ (h j).2⟩, fun h j ↦ ⟨h.1 j, h.2 j⟩⟩
  obtain ⟨κ, _, hb⟩ := bound I
  obtain ⟨Q, ρ, _, hc, hp⟩ := bounded_cofReplacement hk (projective_bound K I hb)
  let T := Functor.const K (C := M) ⋙ Q
  let R := T ⋙ (Functor.whiskeringLeft _ _ M).obj s
  let π : R ⟶ Functor.const SimplexCategory :=
    { app X := Functor.whiskerLeft s (ρ.app ((Functor.const K).obj X))
      naturality := by
        intro X Y f
        exact NatTrans.ext (funext fun n ↦ NatTrans.congr_app
          (ρ.naturality ((Functor.const K).map f)) (s.obj n)) }
  refine ⟨R, π, fun n ↦ ⟨κ, inferInstance, ?_⟩, fun X n ↦ ?_, fun X n ↦ ?_⟩
  · change (T ⋙ (evaluation K M).obj (s.obj n)).IsCardinalAccessible κ
    unfold T
    infer_instance
  · have h := hp ((Functor.const K).obj X)
    rw [← hk, projectiveGenerators_rlp, hI] at h
    exact h (s.obj n)
  · let : HasLimitsOfSize.{u,u} M := hasLimitsOfSize_of_isLocallyPresentable
    have h := (isCofibrant_iff _).1 (hc ((Functor.const K).obj X))
    exact relativeLatching_of_projective (T.obj X) (hco.le _ ((cofibration_iff _).1 h)) b n

variable {C : Type u} [SmallCategory C]

/-- Restrict the same resolution along any diagram. The augmentation is
natural in both the diagram variable and the simplex variable. -/
theorem quillen_of_accessibleFrames (R : M ⥤ SimplexCategory ⥤ M)
    (π : R ⟶ Functor.const SimplexCategory)
    (hp : ∀ X n, trivialFibrations M ((π.app X).app n))
    (hc : ∀ X (n : ℕ), cofibrations M (relativeLatchingMap
      (initial.to (R.obj X)) simplexReedyCategory ⦋n⦌)) (Y : C ⥤ M) :
    let F := Functor.uncurry.obj (Y ⋙ R)
    ∃ p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y,
      (∀ j, trivialFibrations M (p.app j)) ∧ IsQuillenAdjunction (adjunction F) := by
  let F := Functor.uncurry.obj (Y ⋙ R)
  let p : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y :=
    { app j := (π.app (Y.obj j.1)).app j.2
      naturality := by
        intro j k f
        unfold F
        rw [Functor.uncurry_obj_map, Category.assoc]
        change (R.map (Y.map f.1)).app j.2 ≫ (R.obj (Y.obj k.1)).map f.2 ≫ _ = _
        rw [(π.app (Y.obj k.1)).naturality f.2, Functor.const_obj_map]
        erw [Category.comp_id]
        exact NatTrans.congr_app (π.naturality (Y.map f.1)) j.2 }
  refine ⟨p, fun j ↦ hp _ _, isQuillenAdjunction_of_resolution F p
    (fun j ↦ (weakEquivalence_iff _).2 (hp _ _).2) ?_⟩
  intro c n
  have e : Prod.sectR c SimplexCategory ⋙ F = R.obj (Y.obj c) := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro i j f
    change (Functor.uncurry.obj (Y ⋙ R)).map (Prod.mkHom (𝟙 c) f) = 𝟙 _ ≫ (R.obj (Y.obj c)).map f ≫ 𝟙 _
    simp [Functor.uncurry_obj_map]
  rw [e]
  exact hc _ _

omit [IsLocallyPresentable.{u} M] [ModelCategory M] in
/-- Close a small family under all terms of the resolution. The codes
record the finite word of frame operations, so no skeleton or change of
universe is needed, even for a large target. -/
private theorem frameClosure (R : M ⥤ SimplexCategory ⥤ M)
    {κ : Cardinal.{u}} [Fact κ.IsRegular]
    (hr : ∀ n, (R ⋙ (evaluation _ M).obj n).PreservesCardinalPresentable κ)
    {α : Type u} (A : α → M) (ha : ∀ i, IsCardinalPresentable (A i) κ) :
    ∃ (D : Type u) (_ : SmallCategory D) (Y : D ⥤ M), Y.Full ∧ Y.Faithful ∧
      (∀ i, ∃ c, Y.obj c = A i) ∧ (∀ c, IsCardinalPresentable (Y.obj c) κ) ∧
      ∀ c n, ∃ d, Y.obj d = (R.obj (Y.obj c)).obj n := by
  let V (i : α) (l : List SimplexCategory) :=
    l.foldr (fun n X ↦ (R.obj X).obj n) (A i)
  let Y := inducedFunctor (fun p : α × List SimplexCategory ↦ V p.1 p.2)
  refine ⟨_, inferInstance, Y, inferInstance, inferInstance, fun i ↦ ⟨(i, []), rfl⟩,
    ?_, fun c n ↦ ⟨(c.1, n :: c.2), rfl⟩⟩
  rintro ⟨i, l⟩
  change IsCardinalPresentable (V i l) κ
  induction l with
  | nil => exact ha i
  | cons n l ih => exact (hr n).le_inverseImage_isCardinalPresentable _ ih

/-- There is a small full diagram containing any prescribed small family,
closed under the frame terms, for which the *fibrant objects in the diagram*
suffice as derived counit tests. In particular this does not require a new
choice of targets after adjoining the frame terms. -/
theorem exists_boundedPresentation (hI : I.rlp = trivialFibrations M)
    (hJ : J.rlp = fibrations M) {β : Type u} (B : β → M) :
    ∃ (C : Type u) (_ : SmallCategory C) (Y : C ⥤ M), Y.Full ∧ Y.Faithful ∧
      (∀ b, ∃ c, Y.obj c = B b) ∧
      ∃ (F : C × SimplexCategory ⥤ M) (π : F ⟶ CategoryTheory.Prod.fst _ _ ⋙ Y),
        (∀ j, trivialFibrations M (π.app j)) ∧ IsQuillenAdjunction (adjunction F) ∧
        (∀ j, ∃ c, Y.obj c = F.obj j) ∧
        (HomotopyDense F ↔ ∀ a, IsFibrant (Y.obj a) →
          let p := factorizationData (cofibrations _) (trivialFibrations _)
            (initial.to ((singular F).obj (Y.obj a)))
          WeakEquivalence (derivedCounit F p.p)) ∧
        (HomotopyDense F ↔ ∀ a, IsFibrant (Y.obj a) →
          let p := factorizationData (cofibrations _) (trivialFibrations _)
            (initial.to ((singular F).obj (Y.obj a)))
          let d := factorizationData (trivialCofibrations _) (fibrations _)
            (derivedCounit F p.p)
          ∀ c, IsCofibrant (Y.obj c) → VerticalEdges π c d.p) := by
  obtain ⟨R, ρ, hr, hp, hc⟩ := exists_accessibleFrames hI hJ
  obtain ⟨α, D, _, ht⟩ := exists_edgeTests hI hJ
  let E := Sum.elim D B
  obtain ⟨σ, _, hσ⟩ := ObjectProperty.le_isCardinalPresentable.{u} (ObjectProperty.ofObj E)
  let G (n : ULift.{u} SimplexCategory) := R ⋙ (evaluation _ M).obj n.down
  let : ∀ n, (G n).IsAccessible.{u} := fun n ↦ hr n.down
  obtain ⟨κ, _, hk, hg, ι, A, hA, ha, hu⟩ := exists_uniform_densityTargets hI hJ G σ
  have he (i) : IsCardinalPresentable (E i) κ := by
    let : IsCardinalPresentable (E i) σ := hσ _ ⟨i⟩
    exact isCardinalPresentable_of_le _ hk
  obtain ⟨C, _, Y, _, _, hy, hb, hcl⟩ := frameClosure R (κ := κ) (fun n ↦ hg ⟨n⟩)
    (Sum.elim E A) (Sum.rec he ha)
  let F := Functor.uncurry.obj (Y ⋙ R)
  obtain ⟨π, hπ, q⟩ := quillen_of_accessibleFrames R ρ hp hc Y
  have hf (j) : IsCardinalPresentable (F.obj j) κ :=
    (hg ⟨j.2⟩).le_inverseImage_isCardinalPresentable _ (hb j.1)
  have hw : HomotopyDense F ↔ ∀ a, IsFibrant (Y.obj a) →
      let p := factorizationData (cofibrations _) (trivialFibrations _)
        (initial.to ((singular F).obj (Y.obj a)))
      WeakEquivalence (derivedCounit F p.p) := by
    constructor
    · intro hd a hfa p
      let : IsCofibrant p.Z := (isCofibrant_iff_of_isInitial p.i initialIsInitial).2
        ((cofibration_iff _).2 p.hi)
      exact derivedCounit_of_homotopyDense F q hd p.p p.hp
    · intro h
      apply (hu F hf q).2
      intro i
      obtain ⟨a, ea⟩ := hy (.inr i)
      change Y.obj a = A i at ea
      rw [← ea]
      exact h a (by rw [ea]; exact hA i)
  refine ⟨C, inferInstance, Y, inferInstance, inferInstance, fun b ↦ hy (.inl (.inr b)),
    F, π, hπ, q, fun j ↦ hcl j.1 j.2, hw, ?_, ?_⟩
  · intro hd a hfa _ _ c _
    exact verticalEdges_of_boundary π c _ (((homotopyDense_iff_positive F q).1 hd).2 (Y.obj a) c 0)
  · intro h
    apply hw.2
    intro a hfa p
    let d := factorizationData (trivialCofibrations _) (fibrations _) (derivedCounit F p.p)
    let : WeakEquivalence d.i := (weakEquivalence_iff _).2 d.hi.2
    let : Fibration d.p := (fibration_iff _).2 d.hp
    rw [← d.fac, weakEquivalence_precomp_iff]
    apply ht Y (fun i ↦ hy (.inl (.inl i))) π hπ d.p
    intro c hcof
    refine ⟨fun b ↦ ?_, h a hfa c hcof⟩
    obtain ⟨l, hl⟩ := derivedCounit_lift_generator F π c (hπ _) p.p p.hp b
    exact ⟨l ≫ d.i, by rw [Category.assoc, d.fac, hl]⟩

end

end HigherToposTheory.WeakExponentialLimit.Dugger
