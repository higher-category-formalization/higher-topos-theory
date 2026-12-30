module

public import HigherToposTheory.Chapter7.HypercoverFiniteRefinement
public import HigherToposTheory.Chapter1.HomotopyColimitOpposite
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Projective cofibrancy of split hypercovers

The pointwise skeleton of the given simplicial presheaf attaches one copy of a
simplex for each nondegenerate simplex. The splitting identifies these simplices
with restrictions of the chosen representable generators. A lift over a pointwise
trivial Kan fibration is chosen at each generator and extended over its restrictions.
This proves the projective cofibrancy assertion in Dugger–Hollander–Isaksen,
*Hypercovers and simplicial presheaves*, §4.8.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open scoped Simplicial

namespace HigherToposTheory.HypercoverFiniteRefinement

noncomputable section

universe u

variable {C : Type u} [SmallCategory C]

namespace SplitCells

open SimplicialObject.Splitting (IndexSet)

section Splitting

variable {W : Cᵒᵖ ⥤ SSet.{u}} (s : (levels W).Splitting) (V : Cᵒᵖ)

private abbrev evaluatedSplit : (W.obj V).Splitting :=
  s.map ((evaluation _ _).obj V)

private lemma generator_nondegenerate {n : ℕ} (x : (s.N n).obj V) :
    (s.ι n).app V x ∈ (W.obj V).nonDegenerate n := by
  let e := evaluatedSplit s V
  intro h
  obtain ⟨m, hm, f, _, y, hy⟩ := ((W.obj V).mem_degenerate_iff _).1 h
  obtain ⟨A, z, hz⟩ := Cofan.inj_jointly_surjective_of_isColimit
    (e.isColimit (op ⦋m⦌)) y
  have he : (e.cofan _).inj (A.epiComp f.op) z =
      (e.cofan _).inj (IndexSet.id (op ⦋n⦌)) x := by
    rw [e.cofan_inj_id]
    have hn := congrArg (fun k : _ ⟶ (W.obj V) _⦋n⦌ ↦ k z)
      (e.cofan_inj_epi_naturality A f.op)
    exact hn.symm.trans ((congrArg ((W.obj V).map f.op) hz).trans hy)
  have hidx := Cofan.eq_of_inj_apply_eq_of_isColimit (e.isColimit _) _ _ he
  have hlen := congrArg (fun a : IndexSet (op ⦋n⦌) ↦ a.1.unop.len) hidx
  change A.1.unop.len = n at hlen
  have := SimplexCategory.len_le_of_epi A.e
  change A.1.unop.len ≤ m at this
  omega

private def nondegenerateEquiv (n : ℕ) :
    (s.N n).obj V ≃ (W.obj V).nonDegenerate n :=
  Equiv.ofBijective (fun x ↦ ⟨(s.ι n).app V x, generator_nondegenerate s V x⟩) (by
    let e := evaluatedSplit s V
    constructor
    · intro x y h
      apply Cofan.inj_injective_of_isColimit (e.isColimit _) (IndexSet.id (op ⦋n⦌))
      rw [e.cofan_inj_id]
      exact congrArg Subtype.val h
    · intro x
      obtain ⟨A, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit
        (e.isColimit (op ⦋n⦌)) x.val
      have h : (W.obj V).map A.e.op ((s.ι A.1.unop.len).app V y) = x.val := hy
      have : IsIso A.e := (W.obj V).isIso_of_nonDegenerate x A.e _ h
      have hA : A = IndexSet.id (op ⦋n⦌) := by
        exact (IndexSet.eqId_iff_mono A).2 inferInstance
      subst A
      rw [e.cofan_inj_id] at hy
      exact ⟨y, Subtype.ext hy⟩)

end Splitting

open SSet.relativeCellComplexOfMono

private abbrev emptyInclusion (X : SSet.{u}) := (⊥ : X.Subcomplex).ι

private abbrev stage (X : SSet.{u}) (n : ℕ) := skeletonOfMono (emptyInclusion X) n

private lemma stage_eq (X : SSet.{u}) (n : ℕ) : stage X n = X.skeleton n := by
  unfold stage
  rw [show skeletonOfMono (emptyInclusion X) n =
    Subcomplex.range (emptyInclusion X) ⊔ X.skeleton n from rfl]
  simp [Subfunctor.range_ι]

private abbrev cells (X : SSet.{u}) (n : ℕ) := Cell (emptyInclusion X) n

private def cellEquiv (X : SSet.{u}) (n : ℕ) : X.nonDegenerate n ≃ cells X n where
  toFun x := ⟨x.val, x.property, by
    change x.val ∉ (Subcomplex.range (emptyInclusion X)).obj _
    simp [Subfunctor.range_ι]⟩
  invFun c := ⟨c.simplex, c.nonDegenerate⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev transition (X : SSet.{u}) {m n : ℕ} (h : m ≤ n) :
    (stage X m : SSet.{u}) ⟶ stage X n :=
  Subcomplex.homOfLE ((skeletonOfMono (emptyInclusion X)).monotone h)

private def stageMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    (stage X n : SSet.{u}) ⟶ stage Y n :=
  Subcomplex.lift ((stage X n).ι ≫ f) (by
    rw [← Subcomplex.image_eq_range, stage_eq, stage_eq, Subcomplex.image_le_iff]
    change (⨆ (i : Fin n) (x : X.nonDegenerate i), Subcomplex.ofSimplex x.val) ≤ _
    simp only [iSup_le_iff]
    intro j x
    rw [← Subcomplex.image_le_iff, Subcomplex.image_ofSimplex]
    exact Y.ofSimplex_le_skeleton _ j.isLt)

@[reassoc (attr := simp)]
private lemma stageMap_ι {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    stageMap f n ≫ (stage Y n).ι = (stage X n).ι ≫ f := rfl

@[reassoc]
private lemma transition_stageMap {X Y : SSet.{u}} (f : X ⟶ Y) {m n : ℕ} (h : m ≤ n) :
    transition X h ≫ stageMap f n = stageMap f m ≫ transition Y h := by
  apply (cancel_mono (stage Y n).ι).1
  simp only [Category.assoc, stageMap_ι, Subcomplex.homOfLE_ι,
    Subcomplex.homOfLE_ι_assoc]

private abbrev cellChar {X : SSet.{u}} {n : ℕ} (c : cells X n) :
    Δ[n] ⟶ stage X (n + 1) := Subcomplex.lift c.map c.range_map_le

private abbrev boundaryChar {X : SSet.{u}} {n : ℕ} (c : cells X n) :
    (∂Δ[n] : SSet.{u}) ⟶ stage X n :=
  Subcomplex.lift (∂Δ[n].ι ≫ c.map)
    (by simp [Subcomplex.range_comp, Subcomplex.image_le_iff])

@[reassoc]
private lemma boundaryChar_transition {X : SSet.{u}} {n : ℕ} (c : cells X n) :
    boundaryChar c ≫ transition X (Nat.le_succ n) = ∂Δ[n].ι ≫ cellChar c := by
  apply (cancel_mono (stage X (n + 1)).ι).1
  simp

@[reassoc]
private lemma cellChar_stageMap {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    (c : cells X n) (d : cells Y n) (h : f.app _ c.simplex = d.simplex) :
    cellChar c ≫ stageMap f (n + 1) = cellChar d := by
  apply (cancel_mono (stage Y (n + 1)).ι).1
  simp only [Category.assoc, stageMap_ι, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
  exact SSet.yonedaEquiv.injective (by simpa [SSet.yonedaEquiv_comp] using h)

@[reassoc]
private lemma boundaryChar_stageMap {X Y : SSet.{u}} {n : ℕ} (f : X ⟶ Y)
    (c : cells X n) (d : cells Y n) (h : f.app _ c.simplex = d.simplex) :
    boundaryChar c ≫ stageMap f n = boundaryChar d := by
  apply (cancel_mono (transition Y (Nat.le_succ n))).1
  rw [Category.assoc, ← transition_stageMap, boundaryChar_transition_assoc,
    cellChar_stageMap f c d h, boundaryChar_transition]

private lemma stage_hom_ext {X Y : SSet.{u}} {n : ℕ}
    {f g : (stage X (n + 1) : SSet.{u}) ⟶ Y}
    (h : transition X (Nat.le_succ n) ≫ f = transition X (Nat.le_succ n) ≫ g)
    (hc : ∀ c : cells X n, cellChar c ≫ f = cellChar c ≫ g) : f = g := by
  apply (isPushout (emptyInclusion X) n).hom_ext h
  ext c : 1
  simpa only [Category.assoc, b, Sigma.ι_comp_desc_assoc] using hc c

private def stageDesc {X Y : SSet.{u}} {n : ℕ} (f : (stage X n : SSet.{u}) ⟶ Y)
    (g : ∀ _ : cells X n, Δ[n] ⟶ Y)
    (h : ∀ c, boundaryChar c ≫ f = ∂Δ[n].ι ≫ g c) :
    (stage X (n + 1) : SSet.{u}) ⟶ Y :=
  (isPushout (emptyInclusion X) n).desc f (Sigma.desc g) (by
    ext c : 1
    rw [← Category.assoc, Cell.ι_l_assoc]
    simpa [t] using h c)

@[reassoc (attr := simp)]
private lemma transition_stageDesc {X Y : SSet.{u}} {n : ℕ}
    (f : (stage X n : SSet.{u}) ⟶ Y) (g : ∀ _ : cells X n, Δ[n] ⟶ Y) (h) :
    transition X (Nat.le_succ n) ≫ stageDesc f g h = f :=
  (isPushout (emptyInclusion X) n).inl_desc _ _ _

@[reassoc (attr := simp)]
private lemma cellChar_stageDesc {X Y : SSet.{u}} {n : ℕ}
    (f : (stage X n : SSet.{u}) ⟶ Y) (g : ∀ _ : cells X n, Δ[n] ⟶ Y) (h)
    (c : cells X n) : cellChar c ≫ stageDesc f g h = g c := by
  have he : c.ιSigmaStdSimplex ≫ b (emptyInclusion X) n = cellChar c := Sigma.ι_comp_desc _ _
  rw [← he, Category.assoc, stageDesc, (isPushout _ _).inr_desc, Sigma.ι_comp_desc]

section Representatives

variable {W : Cᵒᵖ ⥤ SSet.{u}} (s : (levels W).Splitting)
  {I : ℕ → Type u} (T : ∀ n, I n → C)
  (e : ∀ n, (∐ fun j ↦ yoneda.obj (T n j)) ≅ s.N n)

private abbrev repLeg {n : ℕ} (j : I n) : yoneda.obj (T n j) ⟶ s.N n :=
  Sigma.ι (fun k ↦ yoneda.obj (T n k)) j ≫ (e n).hom

private def labelEquiv (V : Cᵒᵖ) (n : ℕ) :
    (Σ j : I n, V.unop ⟶ T n j) ≃ (s.N n).obj V :=
  Equiv.ofBijective (fun x ↦ (repLeg s T e x.1).app V x.2) (by
    let c := Cofan.mk ((s.N n).obj V) (fun j : I n ↦ (repLeg s T e j).app V)
    have hc : IsColimit c :=
      isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj V) _ (repLeg s T e)
        (IsColimit.ofIsoColimit (coproductIsCoproduct _) (Cofan.ext (e n) (fun _ ↦ rfl)))
    exact (Cofan.nonempty_isColimit_iff_bijective_fromSigma c).1 ⟨hc⟩)

private def repCell (V : Cᵒᵖ) (n : ℕ) :
    (Σ j : I n, V.unop ⟶ T n j) ≃ cells (W.obj V) n :=
  (labelEquiv s T e V n).trans ((nondegenerateEquiv s V n).trans (cellEquiv _ n))

private lemma repCell_restrict {V V' : Cᵒᵖ} (f : V ⟶ V') {n : ℕ}
    (j : I n) (g : V.unop ⟶ T n j) :
    (W.map f).app _ (repCell s T e V n ⟨j, g⟩).simplex =
      (repCell s T e V' n ⟨j, f.unop ≫ g⟩).simplex := by
  exact NatTrans.naturality_apply (repLeg s T e j ≫ s.ι n) f g |>.symm

private abbrev chosenCell {n : ℕ} (j : I n) : cells (W.obj (op (T n j))) n :=
  repCell s T e (op (T n j)) n ⟨j, 𝟙 _⟩

private lemma chosenCell_restrict {V : Cᵒᵖ} {n : ℕ} (j : I n) (g : V.unop ⟶ T n j) :
    (W.map g.op).app _ (chosenCell s T e j).simplex =
      (repCell s T e V n ⟨j, g⟩).simplex := by
  simpa only [Category.comp_id, Quiver.Hom.unop_op] using repCell_restrict s T e g.op j (𝟙 _)

variable {F G : Cᵒᵖ ⥤ SSet.{u}} {p : F ⟶ G} {b₀ : W ⟶ G}

/-- Natural lifts on the pointwise skeleton of the original presheaf. -/
private structure StageLift (p : F ⟶ G) (b₀ : W ⟶ G) (n : ℕ) where
  app : ∀ V, (stage (W.obj V) n : SSet.{u}) ⟶ F.obj V
  naturality : ∀ {V V'} (g : V ⟶ V'),
    stageMap (W.map g) n ≫ app V' = app V ≫ F.map g
  fac : ∀ V, app V ≫ p.app V = (stage (W.obj V) n).ι ≫ b₀.app V

private def stageZeroInitial (X : SSet.{u}) : IsInitial (stage X 0 : SSet.{u}) :=
  (Subcomplex.isInitialBot (X := X)).ofIso
    (Subcomplex.eqToIso ((stage_eq X 0).trans (skeleton_zero X))).symm

private def zeroLift : StageLift p b₀ 0 where
  app V := (stageZeroInitial (W.obj V)).to _
  naturality {V} {_} _ := (stageZeroInitial (W.obj V)).hom_ext _ _
  fac V := (stageZeroInitial (W.obj V)).hom_ext _ _

private def nextLift {n : ℕ} (L : StageLift p b₀ n)
    (fill : ∀ V, HasLiftingProperty ∂Δ[n].ι (p.app V)) :
    {M : StageLift p b₀ (n + 1) //
      ∀ V, transition (W.obj V) (Nat.le_succ n) ≫ M.app V = L.app V} := by
  let square (j : I n) : CommSq (boundaryChar (chosenCell s T e j) ≫ L.app _)
      ∂Δ[n].ι (p.app (op (T n j))) ((chosenCell s T e j).map ≫ b₀.app _) :=
    ⟨by rw [Category.assoc, L.fac]; simp⟩
  letI (V : Cᵒᵖ) := fill V
  let lift (j : I n) := (square j).lift
  let restrict (V : Cᵒᵖ) (a : Σ j : I n, V.unop ⟶ T n j) : Δ[n] ⟶ F.obj V :=
    lift a.1 ≫ F.map a.2.op
  let cellLift (V : Cᵒᵖ) (c : cells (W.obj V) n) :=
    restrict V ((repCell s T e V n).symm c)
  have onRep (V : Cᵒᵖ) (a : Σ j : I n, V.unop ⟶ T n j) :
      cellLift V (repCell s T e V n a) = restrict V a := by
    dsimp only [cellLift]
    rw [Equiv.symm_apply_apply]
  have boundary (V : Cᵒᵖ) (c : cells (W.obj V) n) :
      boundaryChar c ≫ L.app V = ∂Δ[n].ι ≫ cellLift V c := by
    obtain ⟨⟨j, g⟩, rfl⟩ := (repCell s T e V n).surjective c
    rw [onRep, ← boundaryChar_stageMap (W.map g.op) _ _ (chosenCell_restrict s T e j g),
      Category.assoc, L.naturality]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.map g.op) (square j).fac_left.symm |>.trans (Category.assoc _ _ _))
  let app V := stageDesc (L.app V) (cellLift V) (boundary V)
  have step (V : Cᵒᵖ) : transition (W.obj V) (Nat.le_succ n) ≫ app V = L.app V :=
    transition_stageDesc _ _ _
  have onCell (V : Cᵒᵖ) (c : cells (W.obj V) n) :
      cellChar c ≫ app V = cellLift V c := cellChar_stageDesc _ _ _ _
  refine ⟨⟨app, ?_, ?_⟩, step⟩
  · intro V V' g
    apply stage_hom_ext
    · simp only [← Category.assoc, step]
      rw [transition_stageMap, Category.assoc, step, L.naturality]
    · intro c
      obtain ⟨⟨j, f⟩, rfl⟩ := (repCell s T e V n).surjective c
      simp only [← Category.assoc, cellChar_stageMap _ _ _ (repCell_restrict s T e g j f),
        onCell, onRep, restrict]
      simp only [Category.assoc, op_comp, F.map_comp, Quiver.Hom.op_unop]
  · intro V
    apply stage_hom_ext
    · rw [← Category.assoc, step, ← Category.assoc, Subcomplex.homOfLE_ι]
      exact L.fac V
    · intro c
      obtain ⟨⟨j, f⟩, rfl⟩ := (repCell s T e V n).surjective c
      rw [← Category.assoc, onCell, onRep, ← Category.assoc, Subcomplex.lift_ι]
      change (lift j ≫ F.map f.op) ≫ p.app V = _
      rw [Category.assoc, p.naturality, ← Category.assoc, (square j).fac_right,
        Category.assoc, ← b₀.naturality, ← Category.assoc]
      congr 1
      exact SSet.yonedaEquiv.injective (by
        simpa [SSet.yonedaEquiv_comp] using chosenCell_restrict s T e j f)

include e in
private theorem exists_lift
    (fill : ∀ (V : Cᵒᵖ) (n : ℕ), HasLiftingProperty ∂Δ[n].ι (p.app V)) :
    ∃ k : W ⟶ F, k ≫ p = b₀ := by
  let L : ∀ n, StageLift p b₀ n :=
    Nat.rec zeroLift (fun n L ↦ (nextLift s T e L (fun V ↦ fill V n)).val)
  have step (n : ℕ) (V : Cᵒᵖ) :
      transition (W.obj V) (Nat.le_succ n) ≫ (L (n + 1)).app V = (L n).app V :=
    (nextLift s T e (L n) (fun V ↦ fill V n)).property V
  have compatible {m n : ℕ} (h : m ≤ n) (V : Cᵒᵖ) :
      transition (W.obj V) h ≫ (L n).app V = (L m).app V := by
    induction n, h using Nat.le_induction with
    | base => exact Category.id_comp _
    | succ n h ih =>
      rw [show transition (W.obj V) (h.trans (Nat.le_succ n)) =
        transition (W.obj V) h ≫ transition (W.obj V) (Nat.le_succ n) from rfl,
        Category.assoc, step, ih]
  let R (V : Cᵒᵖ) := relativeCellComplexOfMono (emptyInclusion (W.obj V))
  let cocone (V : Cᵒᵖ) : Cocone (R V).F :=
    { pt := F.obj V
      ι.app n := (L n).app V
      ι.naturality _ _ g := (compatible (leOfHom g) V).trans (Category.comp_id _).symm }
  let app (V : Cᵒᵖ) := (R V).isColimit.desc (cocone V)
  have onStage (V : Cᵒᵖ) (n : ℕ) :
      (stage (W.obj V) n).ι ≫ app V = (L n).app V :=
    (R V).isColimit.fac (cocone V) n
  refine ⟨⟨app, ?_⟩, ?_⟩
  · intro V V' g
    apply (R V).isColimit.hom_ext
    intro n
    change (stage (W.obj V) n).ι ≫ W.map g ≫ app V' =
      (stage (W.obj V) n).ι ≫ app V ≫ F.map g
    rw [← stageMap_ι_assoc, onStage, ← Category.assoc, onStage]
    exact (L n).naturality g
  · apply NatTrans.ext
    funext V
    apply (R V).isColimit.hom_ext
    intro n
    change (stage (W.obj V) n).ι ≫ app V ≫ p.app V =
      (stage (W.obj V) n).ι ≫ b₀.app V
    rw [← Category.assoc, onStage]
    exact (L n).fac V

end Representatives

end SplitCells

public section

attribute [local instance] kanQuillenModelCategory

/-- A splitting into coproducts of representables gives projective cofibrancy
of the original simplicial presheaf in the Kan–Quillen model structure. -/
theorem isProjectivelyCofibrant_of_splitting {W : Cᵒᵖ ⥤ SSet.{u}}
    (s : (levels W).Splitting) (hs : ∀ n, IsCoproductOfRepresentables (s.N n)) :
    IsProjectivelyCofibrant W := by
  classical
  choose I T e using hs
  apply (projectiveCofibrations_iff _).2
  intro F G p hp hw
  refine ⟨fun {_ b₀} _ ↦ ?_⟩
  have fill (V : Cᵒᵖ) (n : ℕ) : HasLiftingProperty ∂Δ[n].ι (p.app V) := by
    have : Fibration (p.app V) := (projectiveFibrations_iff _).1 hp V
    have : WeakEquivalence (p.app V) := (diagramWeakEquivalences_iff _).1 hw V
    have : Cofibration (∂Δ[n].ι : (∂Δ[n] : SSet.{u}) ⟶ Δ[n]) :=
      (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    infer_instance
  obtain ⟨k, hk⟩ := SplitCells.exists_lift s T (fun n ↦ (e n).some.symm) (b₀ := b₀) fill
  exact ⟨⟨⟨k, (Functor.isInitialConst Cᵒᵖ initialIsInitial).hom_ext _ _, hk⟩⟩⟩

/-- The underlying simplicial presheaf of a split hypercover is projectively
cofibrant. This uses the very splitting carried by the given hypercover. -/
theorem IsSplitHypercover.isProjectivelyCofibrant
    {J : GrothendieckTopology C} {X : C} {W : Cᵒᵖ ⥤ SSet.{u}}
    {q : W ⟶ representableSSet X} (h : IsSplitHypercover J q) :
    IsProjectivelyCofibrant W := by
  obtain ⟨_, s, hs⟩ := h
  exact isProjectivelyCofibrant_of_splitting s hs

end

end

end HigherToposTheory.HypercoverFiniteRefinement
