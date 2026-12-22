CREATE TABLE players (
  id TEXT PRIMARY KEY NOT NULL,
  name TEXT NOT NULL,
  created INTEGER NOT NULL
);
CREATE TABLE passkeys (
  id TEXT PRIMARY KEY NOT NULL,
  player TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  public_key TEXT NOT NULL,
  counter INTEGER NOT NULL
);
CREATE INDEX passkeys_player ON passkeys(player);
CREATE TABLE sessions (
  digest TEXT PRIMARY KEY NOT NULL,
  player TEXT NOT NULL REFERENCES players(id) ON DELETE CASCADE,
  created INTEGER NOT NULL,
  expires INTEGER NOT NULL
);
CREATE INDEX sessions_expires ON sessions(expires);
CREATE TABLE challenges (
  digest TEXT PRIMARY KEY NOT NULL,
  action TEXT NOT NULL CHECK(action IN ('register','login','add')),
  challenge TEXT NOT NULL,
  player TEXT,
  name TEXT,
  session_digest TEXT,
  expires INTEGER NOT NULL
);
CREATE INDEX challenges_expires ON challenges(expires);
