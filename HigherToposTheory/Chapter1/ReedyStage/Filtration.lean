module

public import HigherToposTheory.Chapter1.ReedyStage.Square
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexUnions
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.Data.Finset.Sort
import all HigherToposTheory.Chapter1.ReedyStage.Square

/-!
# String stages and the initial pushout

The filtration by the dimension of the reduced all-adjoined trace. The initial stage is the strict pushout of the two original maps out of the join of the restricted slices.
-/

@[expose] public section

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u

variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

def stringStage (n : ℕ) : (nerve (F.Stage β)).Subcomplex where
  obj d := {σ | ∀ (m : ℕ) (a : ⦋m⦌ ⟶ d.unop),
    ((nerve (F.Stage β)).map a.op σ) ∈ (nerve (F.Stage β)).nonDegenerate m →
    (∀ i, ((nerve (F.Stage β)).map a.op σ).obj i = F.stageStar β) → m ≤ n}
  map f := by
    intro σ hσ m a ha hstar
    exact hσ m (a ≫ f.unop)
      (by simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] using ha)
      (by simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp, ConcreteCategory.comp_apply] using hstar)

theorem stringStage_mono : Monotone (F.stringStage β) :=
  fun _ _ h _ _ hσ m a ha hstar ↦ (hσ m a ha hstar).trans h

theorem iSup_stringStage : ⨆ n, F.stringStage β n = ⊤ := by
  refine le_antisymm le_top ?_
  intro d σ _
  rw [Subfunctor.iSup_obj]
  refine Set.mem_iUnion.mpr ⟨d.unop.len, ?_⟩
  intro m a ha _
  let : Mono a := (nerve (F.Stage β)).mono_of_nonDegenerate ⟨_, ha⟩ a σ rfl
  exact SimplexCategory.len_le_of_mono a

theorem lowerRange_le_stringStage (n : ℕ) :
    SSet.Subcomplex.range (nerveMap (F.lowerToStage β)) ≤ F.stringStage β n := by
  rintro d σ ⟨τ, rfl⟩ m a _ hstar
  have e := hstar (0 : Fin (m + 1))
  let X := ((nerve (F.Lower β)).map a.op τ).obj (0 : Fin (m + 1))
  have e' : (F.lowerToStage β).obj X = F.stageStar β := e
  have hd : X.obj = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj e'
  have hn : F.earlier β X.obj := X.property
  rw [hd] at hn
  simp [earlier] at hn

end HigherToposTheory.ReedyCategory.GoodFiltration

namespace HigherToposTheory.ReedyStage

universe u

/-- If every transition in an exhaustive sequence of subcomplexes is a categorical equivalence,
the inclusion of its first term is a categorical equivalence. -/
theorem categoricalEquivalence_first_inclusion {X : SSet.{u}} {S : ℕ → X.Subcomplex}
    (hS : Monotone S) (hExhaustive : ⨆ n, S n = ⊤)
    (hNext : ∀ n, SSet.categoricalEquivalences
      (SSet.Subcomplex.homOfLE (hS (Nat.le_succ n)))) :
    SSet.categoricalEquivalences (S 0).ι := by
  let D := hS.functor ⋙ SSet.Subcomplex.toSSetFunctor
  let K := (Functor.const ℕ).obj (S 0).toSSet
  let η : K ⟶ D :=
    { app := fun n ↦ SSet.Subcomplex.homOfLE (hS (Nat.zero_le n))
      naturality := fun _ _ _ ↦ rfl }
  have hη : ∀ n, SSet.categoricalEquivalences (η.app n) := by
    intro n
    induction n with
    | zero =>
      exact SSet.categoricalEquivalences.id_mem _
    | succ n ih =>
      change SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE (hS (Nat.zero_le n))) at ih
      change SSet.categoricalEquivalences (SSet.Subcomplex.homOfLE (hS (Nat.zero_le (n + 1))))
      exact SSet.categoricalEquivalences.comp_mem
        (SSet.Subcomplex.homOfLE (hS (Nat.zero_le n)))
        (SSet.Subcomplex.homOfLE (hS (Nat.le_succ n))) ih (hNext n)
  have hColim := SSet.categoricalEquivalences_colimMap_of_sequence η hη
  let c : Cocone D := ⟨X, ⟨fun n ↦ (S n).ι, fun _ _ _ ↦ rfl⟩⟩
  let hD : IsColimit c := by
    let h : IsLUB (Set.range hS.functor.obj) ⊤ := by
      rw [← hExhaustive]
      exact isLUB_iSup
    exact IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor
      (Preorder.colimitCoconeOfIsLUB hS.functor h).isColimit)
      (Cocone.ext (SSet.Subcomplex.topIso X) (fun _ ↦ rfl))
  let e := (colimit.isColimit D).coconePointUniqueUpToIso hD
  let hK := isColimitConstCocone ℕ (S 0).toSSet
  let eK := hK.coconePointUniqueUpToIso (colimit.isColimit K)
  let : IsIso (colimit.ι K 0) := by
    have h0 : 𝟙 (S 0).toSSet ≫ eK.hom = colimit.ι K 0 :=
      hK.comp_coconePointUniqueUpToIso_hom (colimit.isColimit K) 0
    rw [← h0, Category.id_comp]
    exact eK.isIso_hom
  have hleg : colimit.ι D 0 ≫ e.hom = (S 0).ι :=
    (colimit.isColimit D).comp_coconePointUniqueUpToIso_hom hD 0
  have he : colimit.ι K 0 ≫ colimMap η ≫ e.hom = (S 0).ι := by
    rw [ι_colimMap_assoc, hleg]
    rfl
  rw [← he]
  exact SSet.categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (SSet.categoricalEquivalences.comp_mem _ _ hColim (MorphismProperty.of_isIso _ _))

end HigherToposTheory.ReedyStage

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

set_option backward.isDefEq.respectTransparency false in
theorem degenerateEdge_is_id {C : Type u} [SmallCategory C] {s : (nerve C) _⦋1⦌}
    (hs : s ∈ (nerve C).degenerate 1) : ∃ x : C, s = ComposableArrows.mk₁ (𝟙 x) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hs
  obtain ⟨i, y, rfl⟩ := hs
  have hi : i = 0 := by fin_cases i; rfl
  subst i
  change ComposableArrows C 0 at y
  refine ⟨y.obj 0, ComposableArrows.ext₁ rfl rfl ?_⟩
  change y.map (homOfLE (show (0 : Fin 1) ≤ 0 from le_rfl)) = _
  have hm : homOfLE (show (0 : Fin 1) ≤ 0 from le_rfl) = 𝟙 _ := rfl
  rw [hm, CategoryTheory.Functor.map_id]
  change 𝟙 (y.obj 0) = 𝟙 (y.obj 0) ≫ 𝟙 (y.obj 0) ≫ 𝟙 (y.obj 0)
  simp

theorem endomorphismFaceDegenerate {n : ℕ} {σ : (nerve (F.Stage β)) _⦋n⦌}
    (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌))
    (i j : Fin (n + 1)) (hij : i ≤ j)
    (hi : σ.obj i = F.stageStar β) (hj : σ.obj j = F.stageStar β) :
    (nerve (F.Stage β)).map (SimplexCategory.mkOfLe i j hij).op σ ∈
      (nerve (F.Stage β)).degenerate 1 := by
  by_contra hd
  have hn := (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).2 hd
  have hh : ∀ v, ((nerve (F.Stage β)).map (SimplexCategory.mkOfLe i j hij).op σ).obj v =
      F.stageStar β := by
    intro v
    fin_cases v
    · exact hi
    · exact hj
  exact Nat.not_succ_le_zero 0 (hσ 1 _ hn hh)

set_option backward.isDefEq.respectTransparency false in
theorem starInterval (n : ℕ)
    {σ : (nerve (F.Stage β)) _⦋n⦌} (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌))
    {i j k : Fin (n + 1)} (hik : i ≤ k) (hkj : k ≤ j)
    (hi : σ.obj i = F.stageStar β) (hj : σ.obj j = F.stageStar β) :
    σ.obj k = F.stageStar β := by
  have hd := F.endomorphismFaceDegenerate β hσ i j (hik.trans hkj) hi hj
  obtain ⟨x, hx⟩ := degenerateEdge_is_id hd
  have hcomp : eqToHom hi.symm ≫ σ.map (homOfLE (hik.trans hkj)) ≫ eqToHom hj = 𝟙 _ := by
    let s := (nerve (F.Stage β)).map (SimplexCategory.mkOfLe i j (hik.trans hkj)).op σ
    have h : s = ComposableArrows.mk₁ (𝟙 x) := hx
    have hhom : s.hom = σ.map (homOfLE (hik.trans hkj)) := rfl
    rw [← hhom]
    have hi' : s.obj 0 = F.stageStar β := hi
    have hj' : s.obj 1 = F.stageStar β := hj
    change eqToHom hi'.symm ≫ s.hom ≫ eqToHom hj' = 𝟙 _
    revert hi' hj'
    rw [h]
    intro h0 h1
    cases h0
    simp
  rcases (F.atStage_iff β (σ.obj k).obj).mp (σ.obj k).property with hk | hk
  · let a : F.stageStar β ⟶ σ.obj k := eqToHom hi.symm ≫ σ.map (homOfLE hik)
    let b : σ.obj k ⟶ F.stageStar β := σ.map (homOfLE hkj) ≫ eqToHom hj
    have hab : a ≫ b = 𝟙 _ := by
      dsimp [a, b]
      rw [Category.assoc, ← Category.assoc (σ.map _) (σ.map _), ← Functor.map_comp]
      exact hcomp
    exact False.elim ((F.no_earlier_identity_factorization β).false
      (EarlierFactorization.mk a.hom b.hom (congrArg (fun f : F.stageStar β ⟶ F.stageStar β ↦ f.hom) hab) hk))
  · exact ObjectProperty.FullSubcategory.ext hk

theorem sourceStar_of_stageJoinFunctor_star
    {x : Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β)}
    (h : (F.stageJoinFunctor β).obj x = F.stageStar β) :
    ∃ t : Star.{u}, x = Join.left (Join.right t) := by
  rcases x with (X | X)
  · rcases X with (A | t)
    · have he : A.obj.left = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj h
      have hh := A.property
      change F.earlier β A.obj.left at hh
      rw [he] at hh
      simp [earlier] at hh
    · exact ⟨t, rfl⟩
  · have he : X.obj.right = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj h
    have hh := X.property
    change F.earlier β X.obj.right at hh
    rw [he] at hh
    simp [earlier] at hh

private theorem stageJoinFunctor_map_betweenStars
    {x y : Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β)}
    (k : x ⟶ y) (hx : (F.stageJoinFunctor β).obj x = F.stageStar β)
    (hy : (F.stageJoinFunctor β).obj y = F.stageStar β) :
    (F.stageJoinFunctor β).map k = eqToHom (hx.trans hy.symm) := by
  obtain ⟨x, rfl⟩ := F.sourceStar_of_stageJoinFunctor_star β hx
  obtain ⟨y, rfl⟩ := F.sourceStar_of_stageJoinFunctor_star β hy
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem stageJoinFunctor_const {m : ℕ}
    (τ : ComposableArrows (Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β)) m)
    (hstar : ∀ v, (τ ⋙ F.stageJoinFunctor β).obj v = F.stageStar β) :
    τ ⋙ F.stageJoinFunctor β = (CategoryTheory.Functor.const _).obj (F.stageStar β) := by
  refine CategoryTheory.Functor.ext (h_obj := hstar) ?_
  intro i j k
  change (F.stageJoinFunctor β).map (τ.map k) = eqToHom (hstar i) ≫ 𝟙 _ ≫ eqToHom (hstar j).symm
  rw [F.stageJoinFunctor_map_betweenStars β (τ.map k) (hstar i) (hstar j)]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem stageJoinRange_le_stringStage_zero :
    SSet.Subcomplex.range (F.stageJoinMap β) ≤ F.stringStage β 0 := by
  rintro d σ ⟨z, rfl⟩ m a ha hstar
  by_contra h
  have hm : 0 < m := Nat.lt_of_not_ge h
  let G := F.stageJoinFunctor β
  let e : F.joinWithStar β ⟶ nerve (Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β)) :=
    simplicialJoinBifunctor.map
      ((simplicialJoinBifunctor.map (𝟙 (F.incomingNerve β) ×ₘ (SSet.stdSimplex.isoNerve.{u} 0).hom) ≫
        (nerveJoinIso (F.Incoming β) Star.{u}).inv) ×ₘ 𝟙 (F.outgoingNerve β)) ≫
      (nerveJoinIso _ _).inv
  let τ := (nerve (Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β))).map a.op (e.app d z)
  have hface : (nerve (F.Stage β)).map a.op ((F.stageJoinMap β).app d z) = τ ⋙ G := rfl
  rw [hface] at hstar ha
  rw [F.stageJoinFunctor_const β τ hstar] at ha
  apply ha
  refine ⟨0, hm, SimplexCategory.mkHom (OrderHom.const _ 0), ⟨ComposableArrows.mk₀ (F.stageStar β), ?_⟩⟩
  rfl

noncomputable def zeroComparison :
    pushout (F.lowerJoinMap β) (F.insertSimplicialStar β) ⟶ (F.stringStage β 0).toSSet :=
  pushout.desc ((F.stringStage β 0).lift _ (F.lowerRange_le_stringStage β 0))
    ((F.stringStage β 0).lift _ (F.stageJoinRange_le_stringStage_zero β)) (by
      apply (cancel_mono (F.stringStage β 0).ι).1
      simpa only [Category.assoc, SSet.Subcomplex.lift_ι] using F.stageSquare_comm β)

theorem zeroComparison_comp :
    F.zeroComparison β ≫ (F.stringStage β 0).ι = F.stageComparison β := by
  apply pushout.hom_ext
  · simp [zeroComparison, stageComparison]
  · simp [zeroComparison, stageComparison]

theorem stage_homotopyPushout_of_zeroComparison
    [IsIso (F.zeroComparison β)]
    (hNext : ∀ n, SSet.categoricalEquivalences
      (SSet.Subcomplex.homOfLE (F.stringStage_mono β (Nat.le_succ n)))) :
    letI := joyalModelCategory.{u}
    IsHomotopyPushout (F.stageSquare β) := by
  apply F.homotopyPushout_of_stageComparison β
  rw [← F.zeroComparison_comp β]
  exact SSet.categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (ReedyStage.categoricalEquivalence_first_inclusion (F.stringStage_mono β)
      (F.iSup_stringStage β) hNext)

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

/-- Lift a chain by lifting its vertices and consecutive arrows through a faithful functor. -/
noncomputable def liftChain {A B : Type*} [Category* A] [Category* B] {n : ℕ}
    (G : A ⥤ B) (σ : ComposableArrows B n) (obj : Fin (n + 1) → A)
    (h : ∀ i, G.obj (obj i) = σ.obj i)
    (edge : ∀ i : Fin n, obj i.castSucc ⟶ obj i.succ)
    (hedge : ∀ i : Fin n, G.map (edge i) =
      eqToHom (h i.castSucc) ≫ σ.map (homOfLE (Fin.castSucc_le_succ i)) ≫ eqToHom (h i.succ).symm) :
    {τ : ComposableArrows A n // τ ⋙ G = σ} := by
  refine ⟨ComposableArrows.mkOfObjOfMapSucc obj edge, ComposableArrows.ext h ?_⟩
  intro i hi
  change G.map ((ComposableArrows.mkOfObjOfMapSucc obj edge).map' i (i + 1)) = _
  rw [ComposableArrows.mkOfObjOfMapSucc_map_succ obj edge i hi]
  exact hedge ⟨i, hi⟩

/-- A faithful functor detects equality of chains with the same lifted vertices. -/
theorem chain_eq_of_comp_eq {A B : Type*} [Category* A] [Category* B] {n : ℕ}
    (G : A ⥤ B) [G.Faithful] {σ τ : ComposableArrows A n}
    (h : ∀ i, σ.obj i = τ.obj i) (e : σ ⋙ G = τ ⋙ G) : σ = τ := by
  refine ComposableArrows.ext h (fun i hi ↦ G.map_injective ?_)
  have transport (S T : ComposableArrows B n) (e : S = T)
      {a b : Fin (n + 1)} (k : a ⟶ b) :
      S.map k = eqToHom (congrArg (fun U ↦ U.obj a) e) ≫
        T.map k ≫ eqToHom (congrArg (fun U ↦ U.obj b) e).symm := by
    subst T
    simp
  have he {a b : Fin (n + 1)} (k : a ⟶ b) :
      G.map (σ.map k) = eqToHom (congrArg G.obj (h a)) ≫
        G.map (τ.map k) ≫ eqToHom (congrArg G.obj (h b)).symm := by
    have h' : ∀ a, (σ ⋙ G).obj a = (τ ⋙ G).obj a := fun a ↦ congrArg G.obj (h a)
    suffices (σ ⋙ G).map k = eqToHom (h' a) ≫ (τ ⋙ G).map k ≫ eqToHom (h' b).symm from this
    exact transport (σ ⋙ G) (τ ⋙ G) e k
  simpa only [Functor.map_comp, eqToHom_map] using
    he (homOfLE (Fin.castSucc_le_succ (⟨i, hi⟩ : Fin n)))

end HigherToposTheory.ReedyStage

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

theorem earlier_of_ne_stageStar (X : F.Stage β) (h : X ≠ F.stageStar β) :
    F.earlier β X.obj :=
  ((F.atStage_iff β X.obj).1 X.property).resolve_right
    (fun e ↦ h (ObjectProperty.FullSubcategory.ext e))

/-- Restriction of a chain in the stage without any occurrence of the adjoined object. -/
def lowerChain {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
    (h : ∀ i, σ.obj i ≠ F.stageStar β) : ComposableArrows (F.Lower β) n where
  obj i := ⟨(σ.obj i).obj, F.earlier_of_ne_stageStar β _ (h i)⟩
  map k := ObjectProperty.homMk (σ.map k).hom
  map_id i := ObjectProperty.hom_ext _ (congrArg (fun f ↦ f.hom) (σ.map_id i))
  map_comp f g := ObjectProperty.hom_ext _ (congrArg (fun f ↦ f.hom) (σ.map_comp f g))

theorem lowerChain_comp {n : ℕ} (σ : ComposableArrows (F.Stage β) n)
    (h : ∀ i, σ.obj i ≠ F.stageStar β) : F.lowerChain β σ h ⋙ F.lowerToStage β = σ := rfl

set_option backward.isDefEq.respectTransparency false in
theorem stageZero_map_betweenStars {n : ℕ} {σ : (nerve (F.Stage β)) _⦋n⦌}
    (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌))
    {i j : Fin (n + 1)} (hij : i ≤ j)
    (hi : σ.obj i = F.stageStar β) (hj : σ.obj j = F.stageStar β) :
    σ.map (homOfLE hij) = eqToHom (hi.trans hj.symm) := by
  obtain ⟨x, hx⟩ := degenerateEdge_is_id (F.endomorphismFaceDegenerate β hσ i j hij hi hj)
  let s := (nerve (F.Stage β)).map (SimplexCategory.mkOfLe i j hij).op σ
  have h : s = ComposableArrows.mk₁ (𝟙 x) := hx
  have hi' : s.obj 0 = F.stageStar β := hi
  have hj' : s.obj 1 = F.stageStar β := hj
  change s.hom = eqToHom (hi'.trans hj'.symm)
  revert hi' hj'
  rw [h]
  intro h0 h1
  simp

abbrev ZeroJoin := Join (Join (F.Incoming β) Star.{u}) (F.Outgoing β)

section Chain
variable {n : ℕ} (σ : ComposableArrows (F.Stage β) n) (c : Fin (n + 1))
  (hc : σ.obj c = F.stageStar β)

def incomingAt (i : Fin (n + 1)) (hic : i ≤ c) (hi : σ.obj i ≠ F.stageStar β) :
    F.Incoming β :=
  ⟨Over.mk ((σ.map (homOfLE hic) ≫ eqToHom hc).hom), F.earlier_of_ne_stageStar β _ hi⟩

def outgoingAt (i : Fin (n + 1)) (hci : c ≤ i) (hi : σ.obj i ≠ F.stageStar β) :
    F.Outgoing β :=
  ⟨Under.mk ((eqToHom hc.symm ≫ σ.map (homOfLE hci)).hom), F.earlier_of_ne_stageStar β _ hi⟩

def joinStar : F.ZeroJoin β := .left (.right (ULift.up 0))

/-- The cut at an interval of adjoined vertices, anchored at any vertex in that interval. -/
noncomputable def zeroLiftObj (i : Fin (n + 1)) : F.ZeroJoin β := by
  classical
  exact if hi : σ.obj i = F.stageStar β then F.joinStar β
    else if h : i < c then .left (.left (F.incomingAt β σ c hc i h.le hi))
    else .right (F.outgoingAt β σ c hc i (le_of_not_gt h) hi)

theorem zeroLiftObj_image (i : Fin (n + 1)) :
    (F.stageJoinFunctor β).obj (F.zeroLiftObj β σ c hc i) = σ.obj i := by
  classical
  unfold zeroLiftObj
  split
  · exact (by assumption : σ.obj i = F.stageStar β).symm
  · split <;> rfl

private theorem map_le_comp {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    σ.map (homOfLE hij) ≫ σ.map (homOfLE hjk) = σ.map (homOfLE (hij.trans hjk)) :=
  (σ.map_comp _ _).symm

def incomingAt_hom {i j : Fin (n + 1)}
    (hij : i ≤ j) (hjc : j ≤ c) (hi : σ.obj i ≠ F.stageStar β)
    (hj : σ.obj j ≠ F.stageStar β) :
    (F.incomingAt β σ c hc i (hij.trans hjc) hi) ⟶ (F.incomingAt β σ c hc j hjc hj) :=
  ObjectProperty.homMk (Over.homMk (σ.map (homOfLE hij)).hom (by
    change (σ.map (homOfLE hij) ≫ σ.map (homOfLE hjc) ≫ eqToHom hc).hom =
      (σ.map (homOfLE (hij.trans hjc)) ≫ eqToHom hc).hom
    rw [← Category.assoc, map_le_comp]))

def outgoingAt_hom {i j : Fin (n + 1)}
    (hci : c ≤ i) (hij : i ≤ j) (hi : σ.obj i ≠ F.stageStar β)
    (hj : σ.obj j ≠ F.stageStar β) :
    (F.outgoingAt β σ c hc i hci hi) ⟶ (F.outgoingAt β σ c hc j (hci.trans hij) hj) :=
  ObjectProperty.homMk (Under.homMk (σ.map (homOfLE hij)).hom (by
    change ((eqToHom hc.symm ≫ σ.map (homOfLE hci)) ≫ σ.map (homOfLE hij)).hom =
      (eqToHom hc.symm ≫ σ.map (homOfLE (hci.trans hij))).hom
    rw [Category.assoc, map_le_comp]))

private theorem starHom_image {i j : Fin (n + 1)}
    (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌)) (hij : i ≤ j)
    (hi : σ.obj i = F.stageStar β) (hj : σ.obj j = F.stageStar β) :
    (𝟙 (F.stageStar β)) = eqToHom hi.symm ≫ σ.map (homOfLE hij) ≫ eqToHom hj := by
  rw [F.stageZero_map_betweenStars β hσ hij hi hj]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A consecutive edge lifts through the cut, with its actual image in the stage. -/
theorem zeroLiftObj_edge {i j : Fin (n + 1)}
    (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌)) (hij : i ≤ j) :
    ∃ k : F.zeroLiftObj β σ c hc i ⟶ F.zeroLiftObj β σ c hc j,
      (F.stageJoinFunctor β).map k =
        eqToHom (F.zeroLiftObj_image β σ c hc i) ≫ σ.map (homOfLE hij) ≫
          eqToHom (F.zeroLiftObj_image β σ c hc j).symm := by
  classical
  let G := F.stageJoinFunctor β
  suffices ∀ (x y : F.ZeroJoin β) (hx : G.obj x = σ.obj i) (hy : G.obj y = σ.obj j),
      F.zeroLiftObj β σ c hc i = x → F.zeroLiftObj β σ c hc j = y →
      ∃ k : x ⟶ y, G.map k = eqToHom hx ≫ σ.map (homOfLE hij) ≫ eqToHom hy.symm by
    exact this _ _ (F.zeroLiftObj_image β σ c hc i) (F.zeroLiftObj_image β σ c hc j) rfl rfl
  intro x y hx hy ex ey
  by_cases hi : σ.obj i = F.stageStar β
  · by_cases hj : σ.obj j = F.stageStar β
    · simp only [zeroLiftObj, dite_eq_left hi] at ex
      simp only [zeroLiftObj, dite_eq_left hj] at ey
      subst x
      subst y
      exact ⟨𝟙 _, (CategoryTheory.Functor.map_id _ _).trans (F.starHom_image β σ hσ hij hi hj)⟩
    · have hjc : ¬ j < c := fun e ↦ hj (F.starInterval β n hσ hij e.le hi hc)
      have hci : c ≤ i ∨ i ≤ c := le_total c i
      simp only [zeroLiftObj, dite_eq_left hi] at ex
      simp only [zeroLiftObj, dite_eq_right hj, dite_eq_right hjc] at ey
      subst x
      subst y
      change ∃ k : F.joinStar β ⟶ Join.right (F.outgoingAt β σ c hc j (le_of_not_gt hjc) hj),
        (F.stageJoinFunctor β).map k = _
      refine ⟨Join.edge _ _, ?_⟩
      change eqToHom hc.symm ≫ σ.map (homOfLE (le_of_not_gt hjc)) =
        eqToHom hi.symm ≫ σ.map (homOfLE hij) ≫ eqToHom rfl
      simp only [eqToHom_refl, Category.comp_id]
      rcases hci with hci | hic
      · rw [← map_le_comp F β σ hci hij,
          F.stageZero_map_betweenStars β hσ hci hc hi]
        simp
      · rw [← map_le_comp F β σ hic (le_of_not_gt hjc),
          F.stageZero_map_betweenStars β hσ hic hi hc]
        simp
  · by_cases hic : i < c
    · by_cases hj : σ.obj j = F.stageStar β
      · simp only [zeroLiftObj, dite_eq_right hi, dite_eq_left hic] at ex
        simp only [zeroLiftObj, dite_eq_left hj] at ey
        subst x
        subst y
        refine ⟨(Join.inclLeft _ _).map (Join.edge _ _), ?_⟩
        change σ.map (homOfLE hic.le) ≫ eqToHom hc =
          eqToHom rfl ≫ σ.map (homOfLE hij) ≫ eqToHom hj
        simp only [eqToHom_refl, Category.id_comp]
        rcases le_total j c with hjc | hcj
        · rw [← map_le_comp F β σ hij hjc, Category.assoc,
            F.stageZero_map_betweenStars β hσ hjc hj hc]
          simp
        · rw [← map_le_comp F β σ hic.le hcj, Category.assoc,
            F.stageZero_map_betweenStars β hσ hcj hc hj]
          simp
      · by_cases hjc : j < c
        · simp only [zeroLiftObj, dite_eq_right hi, dite_eq_left hic] at ex
          simp only [zeroLiftObj, dite_eq_right hj, dite_eq_left hjc] at ey
          subst x
          subst y
          refine ⟨(Join.inclLeft _ _).map ((Join.inclLeft _ _).map
            (F.incomingAt_hom β σ c hc hij hjc.le hi hj)), ?_⟩
          change σ.map (homOfLE hij) = eqToHom rfl ≫ σ.map (homOfLE hij) ≫ eqToHom rfl
          simp
        · simp only [zeroLiftObj, dite_eq_right hi, dite_eq_left hic] at ex
          simp only [zeroLiftObj, dite_eq_right hj, dite_eq_right hjc] at ey
          subst x
          subst y
          refine ⟨Join.edge _ _, ?_⟩
          change (σ.map (homOfLE hic.le) ≫ eqToHom hc) ≫
            eqToHom hc.symm ≫ σ.map (homOfLE (le_of_not_gt hjc)) =
            eqToHom rfl ≫ σ.map (homOfLE hij) ≫ eqToHom rfl
          simp [map_le_comp]
    · have hci : c ≤ i := le_of_not_gt hic
      have hcj : ¬ j < c := not_lt_of_ge (hci.trans hij)
      have hj : σ.obj j ≠ F.stageStar β :=
        fun e ↦ hi (F.starInterval β n hσ hci hij hc e)
      simp only [zeroLiftObj, dite_eq_right hi, dite_eq_right hic] at ex
      simp only [zeroLiftObj, dite_eq_right hj, dite_eq_right hcj] at ey
      subst x
      subst y
      refine ⟨(Join.inclRight _ _).map (F.outgoingAt_hom β σ c hc hci hij hi hj), ?_⟩
      change σ.map (homOfLE hij) = eqToHom rfl ≫ σ.map (homOfLE hij) ≫ eqToHom rfl
      simp

/-- The degreewise lift with at least one adjoined vertex. -/
noncomputable def zeroLift
    (hσ : σ ∈ (F.stringStage β 0).obj (op ⦋n⦌)) :
    {τ : ComposableArrows (F.ZeroJoin β) n // τ ⋙ F.stageJoinFunctor β = σ} := by
  classical
  choose edge hedge using fun i : Fin n ↦
    F.zeroLiftObj_edge β σ c hc hσ (Fin.castSucc_le_succ i)
  exact ReedyStage.liftChain (F.stageJoinFunctor β) σ _ (F.zeroLiftObj_image β σ c hc) edge hedge
end Chain
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

set_option backward.isDefEq.respectTransparency false in
theorem join_mkFunctor_faithful {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (G : A ⥤ C) (H : B ⥤ C) [G.Faithful] [H.Faithful]
    (α : CategoryTheory.Prod.fst A B ⋙ G ⟶ CategoryTheory.Prod.snd A B ⋙ H) :
    (Join.mkFunctor G H α).Faithful where
  map_injective {X Y} {f g} e := by
    rcases X with X | X <;> rcases Y with Y | Y
    · exact congrArg ULift.up (G.map_injective e : f.down = g.down)
    · exact Subsingleton.elim _ _
    · exact False.elim (Join.false_of_right_to_left f)
    · exact congrArg ULift.up (H.map_injective e : f.down = g.down)

theorem chain_map_eq_of_comp_eq {A B : Type*} [Category* A] [Category* B]
    (G : A ⥤ B) {n : ℕ} {σ τ : ComposableArrows A n} (h : σ ⋙ G = τ ⋙ G)
    {i j : Fin (n + 1)} (k : i ⟶ j) :
    G.map (σ.map k) = eqToHom (congrArg (fun S ↦ S.obj i) h) ≫ G.map (τ.map k) ≫
      eqToHom (congrArg (fun S ↦ S.obj j) h).symm := by
  let P (S T : ComposableArrows B n) (e : S = T) :=
    S.map k = eqToHom (congrArg (fun U ↦ U.obj i) e) ≫ T.map k ≫
      eqToHom (congrArg (fun U ↦ U.obj j) e).symm
  have he (S T : ComposableArrows B n) (e : S = T) : P S T e := by
    subst T
    simp [P]
  exact he _ _ h

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

instance incomingStage_faithful : (F.incomingStage β).Faithful where
  map_injective e := ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (congrArg (fun f ↦ f.hom) e))

instance outgoingStage_faithful : (F.outgoingStage β).Faithful where
  map_injective e := ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
    (congrArg (fun f ↦ f.hom) e))

private instance : (F.starFunctor β).Faithful where
  map_injective _ := Subsingleton.elim _ _

private instance : (F.intoStarFunctor β).Faithful :=
  ReedyStage.join_mkFunctor_faithful _ _ _

instance stageJoinFunctor_faithful : (F.stageJoinFunctor β).Faithful :=
  ReedyStage.join_mkFunctor_faithful _ _ _

private theorem over_mk_eq {a b s : J} (h : a = b) {f : a ⟶ s} {g : b ⟶ s}
    (e : f = eqToHom h ≫ g) : Over.mk f = Over.mk g := by
  subst b
  simpa using congrArg Over.mk e

private theorem under_mk_eq {a b s : J} (h : a = b) {f : s ⟶ a} {g : s ⟶ b}
    (e : f = g ≫ eqToHom h.symm) : Under.mk f = Under.mk g := by
  subst b
  simpa using congrArg Under.mk e

private theorem toStar_unique {x y : F.ZeroJoin β}
    (hx : (F.stageJoinFunctor β).obj x ≠ F.stageStar β)
    (hy : (F.stageJoinFunctor β).obj y ≠ F.stageStar β)
    (h : (F.stageJoinFunctor β).obj x = (F.stageJoinFunctor β).obj y)
    {f : x ⟶ Join.left (Join.right (ULift.up 0))}
    {g : y ⟶ Join.left (Join.right (ULift.up 0))}
    (hm : (F.stageJoinFunctor β).map f = eqToHom h ≫ (F.stageJoinFunctor β).map g) :
    x = y := by
  rcases x with (a | a) | a
  · rcases y with (b | b) | b
    · congr 2
      apply ObjectProperty.FullSubcategory.ext
      let h' : a.obj.left = b.obj.left := congrArg ObjectProperty.FullSubcategory.obj h
      apply over_mk_eq h'
      have e := congrArg (fun f ↦ f.hom) hm
      change a.obj.hom = (eqToHom h).hom ≫ b.obj.hom at e
      rwa [show (eqToHom h).hom = eqToHom h' from eqToHom_map (F.atStage β).ι h] at e
    · exact (hy rfl).elim
    · exact (Join.false_of_right_to_left g).elim
  · exact (hx rfl).elim
  · exact (Join.false_of_right_to_left f).elim

private theorem fromStar_unique {x y : F.ZeroJoin β}
    (hx : (F.stageJoinFunctor β).obj x ≠ F.stageStar β)
    (hy : (F.stageJoinFunctor β).obj y ≠ F.stageStar β)
    (h : (F.stageJoinFunctor β).obj x = (F.stageJoinFunctor β).obj y)
    {f : Join.left (Join.right (ULift.up 0)) ⟶ x}
    {g : Join.left (Join.right (ULift.up 0)) ⟶ y}
    (hm : (F.stageJoinFunctor β).map f = (F.stageJoinFunctor β).map g ≫ eqToHom h.symm) :
    x = y := by
  rcases x with (a | a) | a
  · exact (Join.false_of_right_to_left (f.down)).elim
  · exact (hx rfl).elim
  · rcases y with (b | b) | b
    · exact (Join.false_of_right_to_left (g.down)).elim
    · exact (hy rfl).elim
    · congr 1
      apply ObjectProperty.FullSubcategory.ext
      let h' : a.obj.right = b.obj.right := congrArg ObjectProperty.FullSubcategory.obj h
      apply under_mk_eq h'
      have e := congrArg (fun f ↦ f.hom) hm
      change a.obj.hom = b.obj.hom ≫ (eqToHom h.symm).hom at e
      rwa [show (eqToHom h.symm).hom = eqToHom h'.symm from eqToHom_map (F.atStage β).ι h.symm] at e

private theorem obj_eq_joinStar {a : F.ZeroJoin β}
    (h : (F.stageJoinFunctor β).obj a = F.stageStar β) :
    a = Join.left (Join.right (ULift.up 0)) := by
  obtain ⟨s, rfl⟩ := F.sourceStar_of_stageJoinFunctor_star β h
  rw [Subsingleton.elim s (ULift.up 0)]

set_option backward.isDefEq.respectTransparency false in
/-- The categorical join map is injective on chains whose image meets the adjoined vertex. -/
theorem zeroChain_injectiveAt {n : ℕ} {σ τ : ComposableArrows (F.ZeroJoin β) n}
    (h : σ ⋙ F.stageJoinFunctor β = τ ⋙ F.stageJoinFunctor β)
    (c : Fin (n + 1)) (hc : (σ ⋙ F.stageJoinFunctor β).obj c = F.stageStar β) : σ = τ := by
  let G := F.stageJoinFunctor β
  have e (i : Fin (n + 1)) : G.obj (σ.obj i) = G.obj (τ.obj i) :=
    congrArg (fun T ↦ T.obj i) h
  have hs := F.obj_eq_joinStar β hc
  have ht := F.obj_eq_joinStar β ((e c).symm.trans hc)
  apply ReedyStage.chain_eq_of_comp_eq G _ h
  intro i
  by_cases hi : G.obj (σ.obj i) = F.stageStar β
  · exact (F.obj_eq_joinStar β hi).trans (F.obj_eq_joinStar β ((e i).symm.trans hi)).symm
  have hj : G.obj (τ.obj i) ≠ F.stageStar β := fun hh ↦ hi ((e i).trans hh)
  rcases le_total i c with hic | hci
  · let f := σ.map (homOfLE hic) ≫ eqToHom hs
    let g := τ.map (homOfLE hic) ≫ eqToHom ht
    apply F.toStar_unique β hi hj (e i) (f := f) (g := g)
    dsimp only [f, g]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map]
    rw [ReedyStage.chain_map_eq_of_comp_eq G h (homOfLE hic)]
    simp [G]
  · let f := eqToHom hs.symm ≫ σ.map (homOfLE hci)
    let g := eqToHom ht.symm ≫ τ.map (homOfLE hci)
    apply F.fromStar_unique β hi hj (e i) (f := f) (g := g)
    dsimp only [f, g]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, Category.assoc]
    rw [ReedyStage.chain_map_eq_of_comp_eq G h (homOfLE hci)]
    simp [G]

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

universe u v

/-- A full functor lifts a chain once a lift of each vertex is specified. -/
noncomputable def liftChainOfFull {A B : Type*} [Category* A] [Category* B]
    {n : ℕ} (G : A ⥤ B) [G.Full] (σ : ComposableArrows B n)
    (obj : Fin (n + 1) → A) (h : ∀ i, G.obj (obj i) = σ.obj i) :
    {τ : ComposableArrows A n // τ ⋙ G = σ} :=
  liftChain G σ obj h (fun i ↦ G.preimage
    (eqToHom (h i.castSucc) ≫ σ.map (homOfLE (Fin.castSucc_le_succ i)) ≫ eqToHom (h i.succ).symm))
    (fun _ ↦ G.map_preimage _)

/-- A faithful functor injective on vertices induces a monomorphism of nerves. -/
theorem mono_nerveMap_of_obj_injective {A B : Type u} [Category.{v} A] [Category.{v} B]
    (G : A ⥤ B) [G.Faithful] (h : Function.Injective G.obj) : Mono (nerveMap G) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  rw [mono_iff_injective]
  intro σ τ e
  apply chain_eq_of_comp_eq G _ e
  intro i
  exact h (congrArg (fun x : (nerve B).obj d ↦ x.obj i) e)

end HigherToposTheory.ReedyStage

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
noncomputable section
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

def zeroJoinIso : F.joinWithStar β ≅ nerve (F.ZeroJoin β) :=
  simplicialJoinBifunctor.mapIso
    (((simplicialJoinBifunctor.mapIso ((Iso.refl (F.incomingNerve β)).prod
      (SSet.stdSimplex.isoNerve.{u} 0))) ≪≫ (nerveJoinIso (F.Incoming β) Star.{u}).symm).prod
        (Iso.refl (F.outgoingNerve β))) ≪≫
    (nerveJoinIso (Join (F.Incoming β) Star.{u}) (F.Outgoing β)).symm

theorem zeroJoinIso_stageJoinMap :
    (F.zeroJoinIso β).hom ≫ nerveMap (F.stageJoinFunctor β) = F.stageJoinMap β := rfl

set_option backward.isDefEq.respectTransparency false in
theorem zeroJoinIso_insert :
    F.insertSimplicialStar β ≫ (F.zeroJoinIso β).hom =
      (nerveJoinIso (F.Incoming β) (F.Outgoing β)).inv ≫ nerveMap (F.insertStar β) := by
  change simplicialJoinBifunctor.map _ ≫ simplicialJoinBifunctor.map _ ≫ _ = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
  change simplicialJoinBifunctor.map
    ((simplicialJoinInl _ _ ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ _) ≫
      (nerveJoinIso _ _).inv) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ _ = _
  rw [← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality, Category.id_comp,
    Category.id_comp]
  have hi : simplicialJoinInl (F.incomingNerve β) (nerve Star.{u}) ≫
      (nerveJoinIso (F.Incoming β) Star.{u}).inv =
      nerveMap (Join.inclLeft (F.Incoming β) Star.{u}) :=
    LeanFormalizations.Quasicategories.nerveJoinIso_inl _ _
  rw [hi]
  apply (cancel_mono (nerveJoinIso (Join (F.Incoming β) Star.{u}) (F.Outgoing β)).hom).1
  have hn := LeanFormalizations.Quasicategories.nerveJoinIso_naturality
    (Join.inclLeft (F.Incoming β) Star.{u}) (𝟭 (F.Outgoing β))
  have hind : nerveMap (𝟭 (F.Outgoing β)) = 𝟙 (F.outgoingNerve β) :=
    nerveFunctor.map_id (Cat.of (F.Outgoing β))
  rw [hind] at hn
  unfold insertStar
  simp only [Iso.symm_hom, Category.assoc, hn, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

private instance : (F.insertStar β).Full where
  map_surjective {x y} f := by
    rcases x with x | x <;> rcases y with y | y
    · exact ⟨ULift.up f.down.down, rfl⟩
    · refine ⟨Join.edge x y, ?_⟩
      exact Subsingleton.elim (α := Join.left (Join.left x) ⟶
        (Join.right y : F.ZeroJoin β)) _ _
    · exact False.elim (Join.false_of_right_to_left f)
    · exact ⟨ULift.up f.down, rfl⟩

private instance : (F.insertStar β).Faithful where
  map_injective {x y} {f g} e := by
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg (fun k : Join.left (Join.left x) ⟶
        (Join.left (Join.left y) : F.ZeroJoin β) ↦ ULift.up k.down.down) e
    · exact Subsingleton.elim _ _
    · exact False.elim (Join.false_of_right_to_left f)
    · exact e

private theorem insertStar_obj_injective : Function.Injective (F.insertStar β).obj := by
  rintro (x | x) (y | y) h
  · exact congrArg Join.left (Join.left.inj (Join.left.inj h))
  · cases h
  · cases h
  · exact congrArg Join.right (Join.right.inj h)

def insertStarObjLift (x : F.ZeroJoin β)
    (hx : (F.stageJoinFunctor β).obj x ≠ F.stageStar β) :
    {y // (F.insertStar β).obj y = x} := by
  rcases x with (x | x) | x
  · exact ⟨.left x, rfl⟩
  · exact (hx rfl).elim
  · exact ⟨.right x, rfl⟩

/-- A simplex in the join lies in the image of the insertion map exactly when its image
in the stage has no adjoined vertex. -/
theorem mem_range_insertSimplicialStar_iff {n : ℕ} (z : (F.joinWithStar β) _⦋n⦌) :
    z ∈ Set.range ((F.insertSimplicialStar β).app (op ⦋n⦌)) ↔
      ∀ i, ((F.stageJoinMap β).app (op ⦋n⦌) z).obj i ≠ F.stageStar β := by
  let d := op ⦋n⦌
  constructor
  · rintro ⟨x, rfl⟩ i h
    have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app (F.stageSquare_comm β) d) x
    have hh : ((nerveMap (F.lowerToStage β)).app d ((F.lowerJoinMap β).app d x)).obj i =
        F.stageStar β := by
      change (nerveMap (F.lowerToStage β)).app d ((F.lowerJoinMap β).app d x) =
        (F.stageJoinMap β).app d ((F.insertSimplicialStar β).app d x) at hcomm
      rw [hcomm]
      exact h
    let a := ((F.lowerJoinMap β).app d x).obj i
    have ha : a.obj = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj hh
    have he := a.property
    change F.earlier β a.obj at he
    rw [ha] at he
    simp [earlier] at he
  · intro hz
    let τ := (F.zeroJoinIso β).hom.app d z
    have hz' : ∀ i, (F.stageJoinFunctor β).obj (τ.obj i) ≠ F.stageStar β := hz
    let w := ReedyStage.liftChainOfFull (F.insertStar β) τ
      (fun i ↦ (F.insertStarObjLift β (τ.obj i) (hz' i)).1)
      (fun i ↦ (F.insertStarObjLift β (τ.obj i) (hz' i)).2)
    let e := nerveJoinIso (F.Incoming β) (F.Outgoing β)
    refine ⟨e.hom.app d w.1, ?_⟩
    apply (mono_iff_injective ((F.zeroJoinIso β).hom.app d)).1 inferInstance
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (F.zeroJoinIso_insert β) d)
      (e.hom.app d w.1)
    change (F.zeroJoinIso β).hom.app d ((F.insertSimplicialStar β).app d (e.hom.app d w.1)) =
      (nerveMap (F.insertStar β)).app d (e.inv.app d (e.hom.app d w.1)) at h
    rw [h]
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id d) w.1
    change e.inv.app d (e.hom.app d w.1) = w.1 at he
    rw [he]
    exact w.2

private instance : (F.lowerToStage β).Faithful :=
  inferInstanceAs ((ObjectProperty.ιOfLE _).Faithful)

private theorem lowerToStage_nerve_mono : Mono (nerveMap (F.lowerToStage β)) :=
  ReedyStage.mono_nerveMap_of_obj_injective _ (fun _ _ h ↦
    ObjectProperty.FullSubcategory.ext (congrArg (fun X : F.Stage β ↦ X.obj) h))

private theorem insertSimplicialStar_mono : Mono (F.insertSimplicialStar β) := by
  let : Mono (nerveMap (F.insertStar β)) :=
    ReedyStage.mono_nerveMap_of_obj_injective _ (F.insertStar_obj_injective β)
  exact mono_of_mono_fac (F.zeroJoinIso_insert β)

set_option backward.isDefEq.respectTransparency false in
/-- The two original maps exhibit the zeroth string stage as their strict pushout. -/
theorem stringStage_zero_isPushout :
    IsPushout (F.lowerJoinMap β) (F.insertSimplicialStar β)
      ((F.stringStage β 0).lift _ (F.lowerRange_le_stringStage β 0))
      ((F.stringStage β 0).lift _ (F.stageJoinRange_le_stringStage_zero β)) := by
  let a := (F.stringStage β 0).lift _ (F.lowerRange_le_stringStage β 0)
  let b := (F.stringStage β 0).lift _ (F.stageJoinRange_le_stringStage_zero β)
  let r := nerveMap (F.lowerToStage β)
  let k := (F.stringStage β 0).ι
  have ha : a ≫ k = r := SSet.Subcomplex.lift_ι _ _
  have hb : b ≫ k = F.stageJoinMap β := SSet.Subcomplex.lift_ι _ _
  let : Mono r := F.lowerToStage_nerve_mono β
  let : Mono (F.insertSimplicialStar β) := F.insertSimplicialStar_mono β
  apply IsPushout.of_forall_isPushout_app
  rintro ⟨⟨n⟩⟩
  let d := op ⦋n⦌
  let : Mono (r.app d) := (NatTrans.mono_iff_mono_app r).1 inferInstance d
  let : Mono (k.app d) := (NatTrans.mono_iff_mono_app k).1 inferInstance d
  let : Mono ((F.insertSimplicialStar β).app d) :=
    (NatTrans.mono_iff_mono_app _).1 inferInstance d
  have hcomm : (F.lowerJoinMap β).app d ≫ r.app d =
      (F.insertSimplicialStar β).app d ≫ (F.stageJoinMap β).app d :=
    NatTrans.congr_app (F.stageSquare_comm β) d
  have pb : IsPullback ((F.lowerJoinMap β).app d) ((F.insertSimplicialStar β).app d)
      (r.app d) ((F.stageJoinMap β).app d) := by
    rw [Types.isPullback_iff]
    refine ⟨hcomm, ?_, ?_⟩
    · intro x y e
      exact (mono_iff_injective _).1 inferInstance e.2
    · intro x y e
      have hy : ∀ i, ((F.stageJoinMap β).app d y).obj i ≠ F.stageStar β := by
        rw [← e]
        intro i hi
        have he := (x.obj i).property
        change F.earlier β (x.obj i).obj at he
        have hx : (x.obj i).obj = F.adjoined β := congrArg ObjectProperty.FullSubcategory.obj hi
        rw [hx] at he
        simp [earlier] at he
      obtain ⟨z, rfl⟩ := (F.mem_range_insertSimplicialStar_iff β y).2 hy
      refine ⟨z, (mono_iff_injective (r.app d)).1 inferInstance ?_, rfl⟩
      exact (ConcreteCategory.congr_hom hcomm z).trans e.symm
  refine Types.isPushout_of_isPullback_of_mono pb
    (NatTrans.congr_app ha d) (NatTrans.congr_app hb d) ?_ ?_
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨σ, hσ⟩
    classical
    by_cases h : ∃ i, σ.obj i = F.stageStar β
    · right
      obtain ⟨c, hc⟩ := h
      let s := F.zeroLift β σ c hc hσ
      let e := F.zeroJoinIso β
      refine ⟨e.inv.app d s.1, Subtype.ext ?_⟩
      have he := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id d) s.1
      change e.hom.app d (e.inv.app d s.1) = s.1 at he
      change (nerveMap (F.stageJoinFunctor β)).app d (e.hom.app d (e.inv.app d s.1)) = σ
      rw [he]
      exact s.2
    · left
      exact ⟨F.lowerChain β σ (not_exists.mp h), Subtype.ext (F.lowerChain_comp β _ _)⟩
  · intro x y hx _ eq
    classical
    have hh := (not_iff_not.mpr (F.mem_range_insertSimplicialStar_iff β x)).1 hx
    obtain ⟨c, hc⟩ := not_forall.mp hh
    let e := F.zeroJoinIso β
    apply (mono_iff_injective (e.hom.app d)).1 inferInstance
    exact F.zeroChain_injectiveAt β eq c (not_not.mp hc)

theorem zeroComparison_isIso : IsIso (F.zeroComparison β) := by
  let e := (F.stringStage_zero_isPushout β).isoPushout.symm
  have h : e.hom = F.zeroComparison β := by
    apply pushout.hom_ext
    · simp [e, zeroComparison]
    · simp [e, zeroComparison]
  rw [← h]
  infer_instance

end
end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial

namespace HigherToposTheory.ReedyCategory.GoodFiltration

universe u
variable {J : Type u} [SmallCategory J] {R : ReedyCategory J}
  (F : GoodFiltration R) (β : Set.Iio F.length)

/-- The ordered positions of all adjoined vertices of a simplex. -/
structure StarPositions {n : ℕ} (σ : (nerve (F.Stage β)) _⦋n⦌) where
  dim : ℕ
  positions : Fin (dim + 1) ↪o Fin (n + 1)
  mem_range (i : Fin (n + 1)) :
    i ∈ Set.range positions ↔ σ.obj i = F.stageStar β

noncomputable def starPositions {n : ℕ} (σ : (nerve (F.Stage β)) _⦋n⦌)
    (h : ∃ i, σ.obj i = F.stageStar β) : F.StarPositions β σ := by
  classical
  let S := Finset.univ.filter fun i ↦ σ.obj i = F.stageStar β
  have hm (i : Fin (n + 1)) : i ∈ S ↔ σ.obj i = F.stageStar β := by simp [S]
  have hp : 0 < S.card := by
    obtain ⟨i, hi⟩ := h
    exact Finset.card_pos.mpr ⟨i, (hm i).2 hi⟩
  let m := S.card - 1
  have hm' : S.card = m + 1 := by dsimp [m]; omega
  exact ⟨m, S.orderEmbOfFin hm', fun i ↦ by rw [Finset.range_orderEmbOfFin]; exact hm i⟩

namespace StarPositions
variable {F β} {n : ℕ} {σ : (nerve (F.Stage β)) _⦋n⦌} (P : F.StarPositions β σ)

def simplexMap : ⦋P.dim⦌ ⟶ ⦋n⦌ := SimplexCategory.mkHom P.positions.toOrderHom

def trace : (nerve (F.Stage β)) _⦋P.dim⦌ := (nerve (F.Stage β)).map P.simplexMap.op σ

theorem obj_trace (i : Fin (P.dim + 1)) : P.trace.obj i = F.stageStar β :=
  (P.mem_range _).1 ⟨i, rfl⟩

/-- Every simplex supported on the adjoined vertices factors through the trace in order. -/
theorem factor {l : ℕ} (a : ⦋l⦌ ⟶ ⦋n⦌)
    (h : ∀ i, ((nerve (F.Stage β)).map a.op σ).obj i = F.stageStar β) :
    ∃ f : ⦋l⦌ ⟶ ⦋P.dim⦌, f ≫ P.simplexMap = a := by
  have h' (i : Fin (l + 1)) := (P.mem_range (a.toOrderHom i)).2 (h i)
  choose f hf using h'
  have hm : Monotone f := by
    intro i j hij
    apply P.positions.le_iff_le.1
    rw [hf i, hf j]
    exact a.toOrderHom.monotone hij
  refine ⟨SimplexCategory.mkHom ⟨f, hm⟩, ?_⟩
  ext i : 3
  exact hf i

/-- The nondegenerate dimension of the trace is exactly the stage bound on the simplex. -/
theorem mem_stringStage_iff {m k : ℕ} (q : ⦋P.dim⦌ ⟶ ⦋m⦌) [Epi q]
    (τ : (nerve (F.Stage β)).nonDegenerate m)
    (hq : P.trace = (nerve (F.Stage β)).map q.op τ.1) :
    σ ∈ (F.stringStage β k).obj (op ⦋n⦌) ↔ m ≤ k := by
  let N := nerve (F.Stage β)
  let : IsSplitEpi q := isSplitEpi_of_epi q
  have hd : N.map ((section_ q) ≫ P.simplexMap).op σ = τ.1 := by
    have h := congrArg (fun a ↦ N.map (section_ q).op a) hq
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      IsSplitEpi.id, op_id, CategoryTheory.Functor.map_id] at h
    simpa only [trace, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h
  constructor
  · intro hσ
    apply hσ m ((section_ q) ≫ P.simplexMap)
    · rw [hd]
      exact τ.2
    · intro i
      exact P.obj_trace ((section_ q).toOrderHom i)
  · intro hmk l a ha hastar
    obtain ⟨b, rfl⟩ := P.factor a hastar
    have hb : N.map (b ≫ q).op τ.1 = N.map (b ≫ P.simplexMap).op σ := by
      simpa only [trace, op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using
        congrArg (fun a ↦ N.map b.op a) hq.symm
    let : Mono (b ≫ q) := N.mono_of_nonDegenerate ⟨_, ha⟩ (b ≫ q) τ.1 hb
    exact (SimplexCategory.len_le_of_mono (b ≫ q)).trans hmk

end StarPositions

/-- A simplex in an open successor stratum has a nondegenerate adjoined trace of exactly
that length, with an ordered surjection from all its adjoined vertices. -/
theorem exists_starTrace_of_mem_succ {n k : ℕ} {σ : (nerve (F.Stage β)) _⦋n⦌}
    (hσ : σ ∈ (F.stringStage β (k + 1)).obj (op ⦋n⦌))
    (hprev : σ ∉ (F.stringStage β k).obj (op ⦋n⦌)) :
    ∃ (P : F.StarPositions β σ) (q : ⦋P.dim⦌ ⟶ ⦋k + 1⦌) (_ : Epi q)
      (τ : (nerve (F.Stage β)).nonDegenerate (k + 1)),
      P.trace = (nerve (F.Stage β)).map q.op τ.1 := by
  classical
  have h : ∃ i, σ.obj i = F.stageStar β := by
    by_contra h
    apply hprev
    intro m a _ ha
    exact (h ⟨a.toOrderHom 0, ha 0⟩).elim
  let P := F.starPositions β σ h
  obtain ⟨m, q, hq, τ, hτ⟩ := (nerve (F.Stage β)).exists_nonDegenerate P.trace
  have hm : m = k + 1 := by
    have h1 := (P.mem_stringStage_iff q τ hτ).1 hσ
    have h2 : ¬ m ≤ k := fun h ↦ hprev ((P.mem_stringStage_iff q τ hτ).2 h)
    omega
  subst m
  exact ⟨P, q, hq, τ, hτ⟩

end HigherToposTheory.ReedyCategory.GoodFiltration

end

section

open CategoryTheory
open scoped CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

universe u v w

theorem subsingleton_joinHom {A B : Type u} [Category.{v} A] [Category.{v} B]
    [Quiver.IsThin A] [Quiver.IsThin B] (x y : Join A B) : Subsingleton (x ⟶ y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact inferInstanceAs (Subsingleton (ULift (x ⟶ y)))
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact inferInstanceAs (Subsingleton PEmpty)
  · exact inferInstanceAs (Subsingleton (ULift (x ⟶ y)))

section

variable {I : Type w} [Preorder I] (p : I → Prop) [DecidablePred p]

/-- The two blocks of an ordered cut in the index category of a chain. -/
def cutObj (i : I) : Join (Subtype p) (Subtype (fun i ↦ ¬ p i)) :=
  if hi : p i then Join.left ⟨i, hi⟩ else Join.right ⟨i, hi⟩

theorem cutObj_left (i : I) (hi : p i) : cutObj p i = Join.left ⟨i, hi⟩ := by
  simp only [cutObj, dite_eq_left hi]

theorem cutObj_right (i : I) (hi : ¬ p i) : cutObj p i = Join.right ⟨i, hi⟩ := by
  simp only [cutObj, dite_eq_right hi]

/-- The index of a chain maps into the join of the pieces of any downward-closed cut. -/
def cutIndex (hp : ∀ {i j}, i ≤ j → p j → p i) :
    I ⥤ Join (Subtype p) (Subtype (fun i ↦ ¬ p i)) where
  obj := cutObj p
  map {i j} f := by
    unfold cutObj
    split <;> split
    · exact (Join.inclLeft _ _).map (homOfLE (leOfHom f))
    · exact Join.edge _ _
    · exact False.elim (by rename_i hi hj; exact hi (hp (leOfHom f) hj))
    · exact (Join.inclRight _ _).map (homOfLE (leOfHom f))
  map_id _ := (subsingleton_joinHom _ _).elim _ _
  map_comp _ _ := (subsingleton_joinHom _ _).elim _ _

theorem cutIndex_map_left {hp : ∀ {i j}, i ≤ j → p j → p i}
    {i j : I} (f : i ⟶ j) (hi : p i) (hj : p j) :
    (cutIndex p hp).map f = eqToHom (cutObj_left p i hi) ≫
      (Join.inclLeft _ _).map (homOfLE (leOfHom f) : (⟨i, hi⟩ : Subtype p) ⟶ ⟨j, hj⟩) ≫
        eqToHom (cutObj_left p j hj).symm :=
  (subsingleton_joinHom _ _).elim _ _

theorem cutIndex_map_right {hp : ∀ {i j}, i ≤ j → p j → p i}
    {i j : I} (f : i ⟶ j) (hi : ¬ p i) (hj : ¬ p j) :
    (cutIndex p hp).map f = eqToHom (cutObj_right p i hi) ≫
      (Join.inclRight _ _).map (homOfLE (leOfHom f) :
        (⟨i, hi⟩ : Subtype (fun i ↦ ¬ p i)) ⟶ ⟨j, hj⟩) ≫
        eqToHom (cutObj_right p j hj).symm :=
  (subsingleton_joinHom _ _).elim _ _

theorem cutIndex_map_cross {hp : ∀ {i j}, i ≤ j → p j → p i}
    {i j : I} (f : i ⟶ j) (hi : p i) (hj : ¬ p j) :
    (cutIndex p hp).map f = eqToHom (cutObj_left p i hi) ≫
      Join.edge (⟨i, hi⟩ : Subtype p) (⟨j, hj⟩ : Subtype (fun i ↦ ¬ p i)) ≫ eqToHom (cutObj_right p j hj).symm :=
  (subsingleton_joinHom _ _).elim _ _

/-- Splice two diagrams over the blocks of the cut into a diagram in their join. -/
def joinCut {A B : Type u} [Category.{v} A] [Category.{v} B]
    (hp : ∀ {i j}, i ≤ j → p j → p i)
    (A₀ : Subtype p ⥤ A) (B₀ : Subtype (fun i ↦ ¬ p i) ⥤ B) :
    I ⥤ Join A B :=
  cutIndex p hp ⋙ Join.mapPair A₀ B₀

section Compare

variable {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
  (hp : ∀ {i j}, i ≤ j → p j → p i)
  (L : Subtype p ⥤ A) (R : Subtype (fun i ↦ ¬ p i) ⥤ B)
  (G : Join A B ⥤ C) (T : I ⥤ C)
  (hL : ∀ i, G.obj (Join.left (L.obj i)) = T.obj i.1)
  (hR : ∀ i, G.obj (Join.right (R.obj i)) = T.obj i.1)

include hL hR in
private theorem joinCut_obj_image (i : I) : ((joinCut p hp L R) ⋙ G).obj i = T.obj i := by
  change G.obj ((Join.mapPair L R).obj (cutObj p i)) = _
  by_cases hi : p i
  · rw [cutObj_left p i hi]
    exact hL ⟨i, hi⟩
  · rw [cutObj_right p i hi]
    exact hR ⟨i, hi⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equality in the target follows from equality on each cut and on the crossing arrows. -/
theorem joinCut_comp_eq
    (hl : ∀ {i j : Subtype p} (f : i ⟶ j),
      G.map ((Join.inclLeft A B).map (L.map f)) =
        eqToHom (hL i) ≫ T.map (homOfLE (leOfHom f)) ≫ eqToHom (hL j).symm)
    (hr : ∀ {i j : Subtype (fun i ↦ ¬ p i)} (f : i ⟶ j),
      G.map ((Join.inclRight A B).map (R.map f)) =
        eqToHom (hR i) ≫ T.map (homOfLE (leOfHom f)) ≫ eqToHom (hR j).symm)
    (hc : ∀ (i : Subtype p) (j : Subtype (fun i ↦ ¬ p i)) (f : i.1 ⟶ j.1),
      G.map (Join.edge (L.obj i) (R.obj j)) = eqToHom (hL i) ≫ T.map f ≫ eqToHom (hR j).symm) :
    joinCut p hp L R ⋙ G = T := by
  refine CategoryTheory.Functor.ext (h_obj := joinCut_obj_image p hp L R G T hL hR) ?_
  intro i j f
  change (Join.mapPair L R ⋙ G).map ((cutIndex p hp).map f) = _
  by_cases hi : p i <;> by_cases hj : p j
  · rw [cutIndex_map_left p f hi hj]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, CategoryTheory.Functor.comp_map,
      Join.mapPair_map_inclLeft, hl, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl
  · rw [cutIndex_map_cross p f hi hj]
    have he : (Join.mapPair L R).map (Join.edge (⟨i, hi⟩ : Subtype p)
        (⟨j, hj⟩ : Subtype (fun i ↦ ¬ p i))) = Join.edge (L.obj ⟨i, hi⟩) (R.obj ⟨j, hj⟩) := rfl
    simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map, eqToHom_map, he]
    rw [hc ⟨i, hi⟩ ⟨j, hj⟩ f]
    simp
  · exact (hi (hp (leOfHom f) hj)).elim
  · rw [cutIndex_map_right p f hi hj]
    simp only [CategoryTheory.Functor.map_comp, eqToHom_map, CategoryTheory.Functor.comp_map,
      Join.mapPair_map_inclRight, hr, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
    rfl

end Compare
end

end HigherToposTheory.ReedyStage

end

section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

namespace HigherToposTheory.ReedyStage

universe u
noncomputable section

/-- The chains in a category all of whose vertices satisfy a specified predicate. -/
def vertexSubcomplex {C : Type u} [SmallCategory C] (p : ObjectProperty C) : (nerve C).Subcomplex where
  obj d := {s | ∀ i : Fin (d.unop.len + 1), p (s.obj i)}
  map a := by
    intro s hs i
    exact hs (a.unop.toOrderHom i)

theorem range_nerveMap_iff {C D : Type u} [SmallCategory C] [SmallCategory D]
    (G : C ⥤ D) [G.Full] (d : SimplexCategoryᵒᵖ) (s : (nerve D).obj d) :
    s ∈ (SSet.Subcomplex.range (nerveMap G)).obj d ↔
      ∀ i, s.obj i ∈ Set.range G.obj := by
  constructor
  · rintro ⟨t, rfl⟩ i
    exact ⟨t.obj i, rfl⟩
  · intro h
    choose obj hobj using h
    let t := liftChainOfFull G s obj hobj
    exact ⟨t.1, t.2⟩

theorem range_vertexInclusion {C : Type u} [SmallCategory C] (p : ObjectProperty C) :
    SSet.Subcomplex.range (nerveMap p.ι) = vertexSubcomplex p := by
  ext d s
  rw [range_nerveMap_iff]
  constructor
  · intro h i
    obtain ⟨X, hX⟩ := h i
    exact hX ▸ X.property
  · exact fun h i ↦ ⟨⟨_, h i⟩, rfl⟩

private theorem augmented_range_congr {X X' Y : SSet.{u}} {f : X ⟶ Y} {g : X' ⟶ Y}
    (h : SSet.Subcomplex.range f = SSet.Subcomplex.range g) (d : AugmentedSimplexCategoryᵒᵖ) :
    Set.range ((terminalAugmentation.map f).app d) =
      Set.range ((terminalAugmentation.map g).app d) := by
  rcases d with ⟨d⟩
  cases d with
  | star =>
    ext z
    let : Subsingleton ((terminalAugmentation.obj Y).obj (op WithInitial.star)) := by
      rw [terminalAugmentation_empty]
      infer_instance
    exact iff_of_true
      ⟨cast (terminalAugmentation_empty X).symm PUnit.unit, Subsingleton.elim _ _⟩
      ⟨cast (terminalAugmentation_empty X').symm PUnit.unit, Subsingleton.elim _ _⟩
  | of d =>
    ext z
    rw [terminalAugmentation_mem_range_of, terminalAugmentation_mem_range_of]
    exact Set.ext_iff.mp (congrArg (fun S : Y.Subcomplex ↦ S.obj (op d)) h) _

/-- A joined image depends only on the images of its two factor maps. -/
theorem joinRange_congr {X X' Y Y' A B : SSet.{u}}
    {f : X ⟶ A} {f' : X' ⟶ A} {g : Y ⟶ B} {g' : Y' ⟶ B}
    (hf : SSet.Subcomplex.range f = SSet.Subcomplex.range f')
    (hg : SSet.Subcomplex.range g = SSet.Subcomplex.range g') :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (f ×ₘ g)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (f' ×ₘ g')) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv A B d).surjective z
  simp only [Subfunctor.range_obj, simplicialJoin_map_mem_range_iff,
    augmented_range_congr hf, augmented_range_congr hg]

private instance joinMapPair_full {A B C D : Type u}
    [SmallCategory A] [SmallCategory B] [SmallCategory C] [SmallCategory D]
    (F : A ⥤ C) (G : B ⥤ D) [F.Full] [G.Full] : (Join.mapPair F G).Full where
  map_surjective {x y} f := by
    rcases x with x | x <;> rcases y with y | y
    · exact ⟨ULift.up (F.preimage f.down), congrArg ULift.up (F.map_preimage _)⟩
    · exact ⟨Join.edge x y,
        Subsingleton.elim (α := Join.left (F.obj x) ⟶ (Join.right (G.obj y) : Join C D)) _ _⟩
    · exact (Join.false_of_right_to_left f).elim
    · exact ⟨ULift.up (G.preimage f.down), congrArg ULift.up (G.map_preimage _)⟩

def joinProperty {A B : Type u} [SmallCategory A] [SmallCategory B] (p : ObjectProperty A) (q : ObjectProperty B) :
    ObjectProperty (Join A B) := by
  intro x
  cases x with
  | left a => exact p a
  | right b => exact q b

theorem range_nerveMap_joinInclusion {A B : Type u} [SmallCategory A] [SmallCategory B]
    (p : ObjectProperty A) (q : ObjectProperty B) :
    SSet.Subcomplex.range (nerveMap (Join.mapPair p.ι q.ι)) =
      vertexSubcomplex (joinProperty p q) := by
  ext d s
  rw [range_nerveMap_iff]
  suffices ∀ x : Join A B, x ∈ Set.range (Join.mapPair p.ι q.ι).obj ↔ joinProperty p q x by
    exact forall_congr' (fun i ↦ this (s.obj i))
  intro x
  constructor
  · rintro ⟨a | b, rfl⟩
    · exact a.property
    · exact b.property
  · cases x
    · exact fun h ↦ ⟨Join.left ⟨_, h⟩, rfl⟩
    · exact fun h ↦ ⟨Join.right ⟨_, h⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a join of nerves, the joined vertex restrictions impose the two predicates
on their respective sides. This also applies after transporting the factor maps by isomorphisms. -/
theorem range_joinMap_vertexSubcomplex {A B : Type u} [SmallCategory A] [SmallCategory B]
    {X X' Y Y' : SSet.{u}} (eX : X ≅ nerve A) (eY : Y ≅ nerve B)
    (f : X' ⟶ X) (g : Y' ⟶ Y) (p : ObjectProperty A) (q : ObjectProperty B)
    (hf : SSet.Subcomplex.range (f ≫ eX.hom) = vertexSubcomplex p)
    (hg : SSet.Subcomplex.range (g ≫ eY.hom) = vertexSubcomplex q) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (f ×ₘ g) ≫
      (simplicialJoinBifunctor.mapIso (eX.prod eY)).hom ≫ (nerveJoinIso A B).inv) =
        vertexSubcomplex (joinProperty p q) := by
  change SSet.Subcomplex.range (simplicialJoinBifunctor.map (f ×ₘ g) ≫
    simplicialJoinBifunctor.map (eX.hom ×ₘ eY.hom) ≫ (nerveJoinIso A B).inv) = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, SSet.Subcomplex.range_comp]
  change (SSet.Subcomplex.range (simplicialJoinBifunctor.map
    ((f ≫ eX.hom) ×ₘ (g ≫ eY.hom)))).image (nerveJoinIso A B).inv = _
  rw [joinRange_congr (hf.trans (range_vertexInclusion p).symm)
    (hg.trans (range_vertexInclusion q).symm), ← SSet.Subcomplex.range_comp]
  have he : simplicialJoinBifunctor.map (nerveMap p.ι ×ₘ nerveMap q.ι) ≫ (nerveJoinIso A B).inv =
      (nerveJoinIso p.FullSubcategory q.FullSubcategory).inv ≫ nerveMap (Join.mapPair p.ι q.ι) := by
    apply (cancel_epi (nerveJoinIso p.FullSubcategory q.FullSubcategory).hom).1
    rw [Iso.hom_inv_id_assoc, ← Category.assoc]
    have h := LeanFormalizations.Quasicategories.nerveJoinIso_naturality p.ι q.ι
    change nerveMap (Join.mapPair p.ι q.ι) ≫ (nerveJoinIso A B).hom =
      (nerveJoinIso p.FullSubcategory q.FullSubcategory).hom ≫
        simplicialJoinBifunctor.map (nerveMap p.ι ×ₘ nerveMap q.ι) at h
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [he, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top,
    SSet.Subcomplex.image_top, range_nerveMap_joinInclusion]

set_option backward.isDefEq.respectTransparency false in
theorem range_joinMap_vertexSubcomplex_iSup_right {A B : Type u}
    [SmallCategory A] [SmallCategory B] {I : Type*} [Nonempty I]
    {X X' Y Y' : SSet.{u}} (eX : X ≅ nerve A) (eY : Y ≅ nerve B)
    (f : X' ⟶ X) (g : Y' ⟶ Y) (p : ObjectProperty A) (q : I → ObjectProperty B)
    (hf : SSet.Subcomplex.range (f ≫ eX.hom) = vertexSubcomplex p)
    (hg : SSet.Subcomplex.range (g ≫ eY.hom) = ⨆ i, vertexSubcomplex (q i)) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (f ×ₘ g) ≫
      (simplicialJoinBifunctor.mapIso (eX.prod eY)).hom ≫ (nerveJoinIso A B).inv) =
        ⨆ i, vertexSubcomplex (joinProperty p (q i)) := by
  change SSet.Subcomplex.range (simplicialJoinBifunctor.map (f ×ₘ g) ≫
    simplicialJoinBifunctor.map (eX.hom ×ₘ eY.hom) ≫ (nerveJoinIso A B).inv) = _
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, SSet.Subcomplex.range_comp]
  change (SSet.Subcomplex.range (simplicialJoinBifunctor.map
    ((f ≫ eX.hom) ×ₘ (g ≫ eY.hom)))).image (nerveJoinIso A B).inv = _
  rw [joinRange_congr (by simp [hf])
    (by simp [hg]) (f' := (vertexSubcomplex p).ι)
      (g' := (⨆ i, vertexSubcomplex (q i)).ι)]
  have hdistrib :
      SSet.Subcomplex.range (simplicialJoinBifunctor.map
        ((vertexSubcomplex p).ι ×ₘ (⨆ i, vertexSubcomplex (q i)).ι)) =
      ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map
        ((vertexSubcomplex p).ι ×ₘ (vertexSubcomplex (q i)).ι)) := by
    have ha (Y' : SSet.{u}) (l : Y' ⟶ nerve B) :
        simplicialJoinBifunctor.map ((vertexSubcomplex p).ι ×ₘ l) =
          simplicialJoinBifunctor.map (𝟙 (vertexSubcomplex p).toSSet ×ₘ l) ≫
            simplicialJoinBifunctor.map ((vertexSubcomplex p).ι ×ₘ 𝟙 (nerve B)) := by
      rw [← CategoryTheory.Functor.map_comp]
      congr 1
    have hd : SSet.Subcomplex.range (simplicialJoinBifunctor.map
        (𝟙 (vertexSubcomplex p).toSSet ×ₘ (⨆ i, vertexSubcomplex (q i)).ι)) =
        ⨆ i, SSet.Subcomplex.range (simplicialJoinBifunctor.map
          (𝟙 (vertexSubcomplex p).toSSet ×ₘ (vertexSubcomplex (q i)).ι)) :=
      LeanFormalizations.Quasicategories.simplicialJoin_range_iSup_right _ _
    rw [ha, SSet.Subcomplex.range_comp, hd, SSet.Subcomplex.image_iSup]
    congr 1
    funext i
    rw [← SSet.Subcomplex.range_comp, ← ha]
  rw [hdistrib, SSet.Subcomplex.image_iSup]
  congr 1
  funext i
  rw [← SSet.Subcomplex.range_comp]
  have he := range_joinMap_vertexSubcomplex (Iso.refl (nerve A)) (Iso.refl (nerve B))
    (vertexSubcomplex p).ι (vertexSubcomplex (q i)).ι p (q i) (by simp) (by simp)
  change SSet.Subcomplex.range
    (_ ≫ simplicialJoinBifunctor.map (𝟙 (nerve A, nerve B)) ≫ _) = _ at he
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using he

theorem range_nerveMap_inclRight {A B : Type u} [SmallCategory A] [SmallCategory B] :
    SSet.Subcomplex.range (nerveMap (Join.inclRight A B)) =
      vertexSubcomplex (joinProperty (fun _ : A ↦ False) (fun _ : B ↦ True)) := by
  ext d z
  rw [range_nerveMap_iff]
  suffices ∀ x : Join A B, x ∈ Set.range (Join.inclRight A B).obj ↔
      joinProperty (fun _ : A ↦ False) (fun _ : B ↦ True) x by
    exact forall_congr' fun i ↦ this (z.obj i)
  rintro (x | x)
  · constructor
    · rintro ⟨_, h⟩
      cases h
    · exact False.elim
  · exact iff_of_true ⟨x, rfl⟩ trivial

set_option backward.isDefEq.respectTransparency false in
theorem range_joinInr_vertexSubcomplex {A B : Type u} [SmallCategory A] [SmallCategory B]
    {X Y : SSet.{u}} (eX : X ≅ nerve A) (eY : Y ≅ nerve B) :
    SSet.Subcomplex.range (simplicialJoinInr X Y ≫
        (simplicialJoinBifunctor.mapIso (eX.prod eY)).hom ≫ (nerveJoinIso A B).inv) =
      vertexSubcomplex (joinProperty (fun _ : A ↦ False) (fun _ : B ↦ True)) := by
  rw [← Category.assoc]
  change SSet.Subcomplex.range (simplicialJoinInr X Y ≫
    simplicialJoinBifunctor.map (eX.hom ×ₘ eY.hom) ≫ (nerveJoinIso A B).inv) = _
  have h : simplicialJoinInr (nerve A) (nerve B) ≫ (nerveJoinIso A B).inv =
      nerveMap (Join.inclRight A B) := LeanFormalizations.Quasicategories.nerveJoinIso_inr A B
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, h,
    SSet.Subcomplex.range_comp, SSet.Subcomplex.range_eq_top,
    SSet.Subcomplex.image_top, range_nerveMap_inclRight]

theorem range_iso_is_vertexSubcomplex {A : Type u} [SmallCategory A] {X : SSet.{u}}
    (e : X ≅ nerve A) :
    SSet.Subcomplex.range (𝟙 X ≫ e.hom) = vertexSubcomplex (fun _ : A ↦ True) := by
  rw [Category.id_comp, SSet.Subcomplex.range_eq_top]
  ext d z
  simp [vertexSubcomplex]

end
end HigherToposTheory.ReedyStage

end
